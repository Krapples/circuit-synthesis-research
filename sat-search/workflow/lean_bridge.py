"""Emit exact desk theorems from independently checked evidence."""

from dataclasses import replace
import re

from cascade import check_witness, construct
from classify import CircuitSpec, FiniteEquality


MODULE = re.compile(r"PEqualNP\.Outside\.[A-Za-z][A-Za-z0-9_]*")
IMPORT = re.compile(r"(?:PEqualNP|Mathlib)(?:\.[A-Za-z0-9_]+)*")
MODEL_IMPORT = "PEqualNP.Defs"
LEAF_IMPORTS = {
    "rect-bound": "PEqualNP.Defs.Represents",
    "rect-exists": "PEqualNP.Defs.Represents",
    "two-literal": "PEqualNP.Defs.MetaComplexityLgpMono",
}


def counterexample(spec):
    differing = (spec.left ^ spec.right) & ((1 << spec.size) - 1)
    return (differing & -differing).bit_length() - 1 if differing else None


def exclude_zero_rectangle(statement, spec):
    """Prove zero-gate impossibility by checking projections and the absent output."""
    if spec.shape != "rect-bound" or construct(replace(spec, budget=0)) is not None:
        raise ValueError("missing zero-gate exclusion")
    bound = statement.rstrip().rsplit(None, 1)[0]
    table = bound.removeprefix("PEqualNP.Represents.RepSizeAtMost").strip()
    n, m = spec.rectangle
    row = next(i for i, (_, target) in enumerate(spec.rows) if target)
    u, v = divmod(row, m)
    circuit = "PEqualNP.CircuitLowerBounds.Circuit"
    one_each = "PEqualNP.Represents.oneEach"
    return [
        f"  suffices h : (¬ ({bound} 0)) ∧ ({statement}) from h.2",
        "  refine ⟨?_, ?_⟩",
        "  · rintro ⟨⟨gates, output⟩, _, hsize, hrep⟩",
        "    change gates.length ≤ 0 at hsize",
        "    have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsize)",
        "    subst gates",
        f"    have badWire : ∀ i : Fin {n + m}, ∃ u : Fin {n}, ∃ v : Fin {m},",
        f"        (⟨[], i.val⟩ : {circuit}).eval ({one_each} u v) ≠ ({table}) u v := by",
        "      decide +kernel",
        f"    by_cases hin : output < {n + m}",
        "    · obtain ⟨u, v, hbad⟩ := badWire ⟨output, hin⟩",
        "      exact hbad (hrep u v)",
        f"    · let u : Fin {n} := ⟨{u}, by decide⟩",
        f"      let v : Fin {m} := ⟨{v}, by decide⟩",
        f"      have hlen : ({one_each} u v).length = {n + m} := by decide +kernel",
        f"      have hfalse : (⟨[], output⟩ : {circuit}).eval ({one_each} u v) = false := by",
        f"        change ({one_each} u v).getD output false = false",
        "        apply List.getD_eq_default",
        "        rw [hlen]",
        "        exact Nat.le_of_not_lt hin",
        f"      have htrue : ({table}) u v = true := by decide +kernel",
        "      exact (by decide : false ≠ true) (hfalse.symm.trans ((hrep u v).trans htrue))",
    ]


def render(module, statement, imports, spec, mode, evidence, *, minimum=None):
    if not MODULE.fullmatch(module) or any(not IMPORT.fullmatch(name) for name in imports):
        raise ValueError("invalid Lean module or import")
    if mode not in {"check", "refute"}:
        raise ValueError("unsupported official checker mode")
    extra_imports = []
    if minimum not in {None, 0, 1}:
        raise ValueError("unsupported minimum proof")
    if isinstance(spec, CircuitSpec):
        if minimum is not None and minimum != spec.budget:
            raise ValueError("minimum does not match the instantiated gate bound")
        if mode != "check" or not check_witness(spec, evidence):
            raise ValueError("circuit witness failed independent validation")
        definition = LEAF_IMPORTS[spec.shape]
        if definition in imports:
            selected = definition
        elif spec.shape == "two-literal" and spec.basis == "FanInTwo" and (
            "PEqualNP.Defs.MetaComplexity" in imports
        ):
            selected = "PEqualNP.Defs.MetaComplexity"
        elif MODEL_IMPORT in imports:
            selected = MODEL_IMPORT
        else:
            raise ValueError(f"no allowed import for {spec.shape} definitions")
        gates = ", ".join(f"⟨.{op}, [{', '.join(map(str, ins))}]⟩" for op, ins in evidence.gates)
        basis = f"PEqualNP.MetaComplexity.{spec.basis}"
        body = [f"  refine ⟨⟨[{gates}], {evidence.output}⟩, ?_, by decide +kernel, by decide +kernel⟩",
                f"  unfold {basis}", "  intro g hg"]
        if len(evidence.gates) == 1:
            body.extend(["  simp only [List.mem_singleton] at hg", "  subst g", "  simp"])
        elif evidence.gates:
            body.extend(["  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg",
                         "  rcases hg with " + " | ".join(["rfl"] * len(evidence.gates)) + " <;> simp"])
        else:
            body.append("  simp at hg")
        if minimum == 1:
            extra_imports.append("import Mathlib.Data.List.GetD")
            lower = exclude_zero_rectangle(statement.strip(), spec)
            body = lower + ["  · " + body[0][2:], *("  " + line for line in body[1:])]
    elif isinstance(spec, FiniteEquality):
        selected = "Mathlib.Data.Fintype.Basic"
        index = counterexample(spec)
        if mode == "check" and index is None:
            body = ["  decide +kernel"]
        elif mode == "refute" and index is not None and evidence == index:
            body = [
                "  intro h",
                f"  have hrow := h (⟨{index}, by decide⟩ : Fin {spec.size})",
                f"  exact (by decide +kernel : ¬ (({spec.left} : ℕ).testBit {index} = "
                f"({spec.right} : ℕ).testBit {index})) hrow",
            ]
        else:
            raise ValueError("finite equality evidence does not prove the required polarity")
    else:
        raise ValueError("unsupported Lean proof obligation")
    theorem_type = f"({statement})" if mode == "check" else f"¬ ({statement})"
    return "\n".join([f"import {selected}", *extra_imports, "",
                      "set_option maxRecDepth 50000 in", "set_option maxHeartbeats 4000000 in",
                      f"theorem {module} : {theorem_type} := by", *body, ""])

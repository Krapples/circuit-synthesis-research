"""Emit exact desk theorems from independently checked evidence."""

import re

from cascade import check_witness
from classify import CircuitSpec, FiniteEquality


MODULE = re.compile(r"PEqualNP\.Outside\.[A-Za-z][A-Za-z0-9_]*")
IMPORT = re.compile(r"PEqualNP(?:\.[A-Za-z0-9_]+)+")
MODEL_IMPORT = "PEqualNP.Defs"
LEAF_IMPORTS = {
    "rect-bound": "PEqualNP.Defs.Represents",
    "rect-exists": "PEqualNP.Defs.Represents",
    "two-literal": "PEqualNP.Defs.MetaComplexityLgpMono",
}


def counterexample(spec):
    differing = (spec.left ^ spec.right) & ((1 << spec.size) - 1)
    return (differing & -differing).bit_length() - 1 if differing else None


def render(module, statement, imports, spec, mode, evidence):
    if not MODULE.fullmatch(module) or any(not IMPORT.fullmatch(name) for name in imports):
        raise ValueError("invalid Lean module or import")
    if mode not in {"check", "refute"}:
        raise ValueError("unsupported official checker mode")
    selected = ["Mathlib"]
    if isinstance(spec, CircuitSpec):
        if mode != "check" or not check_witness(spec, evidence):
            raise ValueError("circuit witness failed independent validation")
        definition = LEAF_IMPORTS[spec.shape]
        if MODEL_IMPORT in imports:
            selected.append(MODEL_IMPORT)
        elif definition in imports:
            selected.append(definition)
        elif spec.shape == "two-literal" and spec.basis == "FanInTwo" and (
            "PEqualNP.Defs.MetaComplexity" in imports
        ):
            selected.append("PEqualNP.Defs.MetaComplexity")
        else:
            raise ValueError(f"no allowed import for {spec.shape} definitions")
        gates = ", ".join(f"⟨.{op}, [{', '.join(map(str, ins))}]⟩" for op, ins in evidence.gates)
        basis = f"PEqualNP.MetaComplexity.{spec.basis}"
        body = [f"  refine ⟨⟨[{gates}], {evidence.output}⟩, ?_, by decide +kernel, by decide +kernel⟩",
                f"  unfold {basis}", "  intro g hg"]
        if evidence.gates:
            body.extend(["  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg",
                         "  rcases hg with " + " | ".join(["rfl"] * len(evidence.gates)) + " <;> simp"])
        else:
            body.append("  simp at hg")
    elif isinstance(spec, FiniteEquality):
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
    return "\n".join([*(f"import {name}" for name in selected), "",
                      "set_option maxRecDepth 50000 in", "set_option maxHeartbeats 4000000 in",
                      f"theorem {module} : {theorem_type} := by", *body, ""])

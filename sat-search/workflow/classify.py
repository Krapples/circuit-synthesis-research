"""Recognize a bounded, explicit fragment of PEqualNP's Lean statements."""

from dataclasses import dataclass
import re


KINDS = ("search", "value", "refute", "prove", "cut")
EXISTS = (
    r"∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, "
    r"PEqualNP\.MetaComplexity\.(?P<basis>FanInTwo|Monotone2) C ∧ C\.size ≤ (?P<size>[0-9]{1,3}) ∧ "
)
MASK = r"(?:\((?P<typed>[0-9]{1,1024}) : ℕ\)|(?P<plain>[0-9]{1,1024}))"
BINDERS = (
    r"(?:\(u : Fin (?P<n>[0-9]{1,2})\) \(v : Fin (?P<m>[0-9]{1,2})\)"
    r"|u v : Fin (?P<square>[0-9]{1,2}))"
)
RECT = (
    r"\(fun " + BINDERS + r" => " + MASK
    + r"\.testBit \((?P<stride>[0-9]{1,2}) \* u\.val \+ v\.val\)\)"
)
RECT_BOUND = re.compile(
    r"PEqualNP\.Represents\.RepSizeAtMost " + RECT + r" (?P<size>[0-9]{1,3})"
)
RECT_EXISTS = re.compile(EXISTS + r"PEqualNP\.Represents\.Represents " + RECT + " C")
TWO_LIT = re.compile(
    EXISTS + r"∀ i j : Fin (?P<n>[0-9]{1,2}), C\.eval "
    r"\(List\.ofFn fun k : Fin (?P=n) => decide \(k = i ∨ k = j\)\) = "
    + MASK + r"\.testBit \((?P<stride>[0-9]{1,2}) \* min i\.val j\.val \+ max i\.val j\.val\)"
)
FINITE_EQUALITY = re.compile(
    r"∀ i : Fin (?P<n>[0-9]{1,3}), \((?P<left>[0-9]{1,1024}) : ℕ\)\.testBit i\.val"
    r" = \((?P<right>[0-9]{1,1024}) : ℕ\)\.testBit i\.val"
)


@dataclass(frozen=True)
class CircuitSpec:
    shape: str
    inputs: int
    budget: int
    basis: str
    rows: tuple[tuple[int, bool], ...]  # input mask, expected output
    rectangle: tuple[int, int] | None = None


@dataclass(frozen=True)
class FiniteEquality:
    size: int
    left: int
    right: int


def classify(statement, kind):
    """Return a specification only when the entire supported statement matches."""
    if kind not in KINDS:
        raise ValueError(f"unknown desk kind: {kind}")
    if not isinstance(statement, str) or len(statement) > 4096:
        return None
    # Restrict to the ordinary whitespace understood by these Lean templates.
    source = re.sub(r"[ \t\r\n]+", " ", statement).strip(" ")
    if kind in {"prove", "refute"} and (match := FINITE_EQUALITY.fullmatch(source)):
        return FiniteEquality(*(int(match[key]) for key in ("n", "left", "right")))
    if kind not in {"search", "prove", "value"}:
        return None
    for shape, pattern in (("rect-bound", RECT_BOUND), ("rect-exists", RECT_EXISTS),
                           ("two-literal", TWO_LIT)):
        match = pattern.fullmatch(source)
        if match is None:
            continue
        groups = match.groupdict()
        n = int(groups["n"] or groups["square"])
        m = n if shape == "two-literal" else int(groups["m"] or groups["square"])
        if int(groups["stride"]) != m:
            return None
        mask = int(groups["typed"] or groups["plain"])
        basis = groups.get("basis") or "Monotone2"
        if shape == "two-literal":
            rows = tuple(((1 << i) | (1 << j), bool((mask >> (n * i + j)) & 1))
                         for i in range(n) for j in range(i, n))
            return CircuitSpec(shape, n, int(groups["size"]), basis, rows)
        rows = tuple(((1 << u) | (1 << (n + v)), bool((mask >> (m * u + v)) & 1))
                     for u in range(n) for v in range(m))
        return CircuitSpec(shape, n + m, int(groups["size"]), basis, rows, (n, m))
    return None


def classify_value(template, holes, maximum):
    """Recognize value templates whose only variable is the upper gate bound."""
    if type(holes) is not int or holes != 1 or type(maximum) is not int or maximum < 0:
        return None
    if not isinstance(template, str) or template.count("@@VALUE@@") != 1:
        return None
    # A marker bigger than any input dimension can only match the budget.
    marker = 913
    spec = classify(template.replace("@@VALUE@@", str(marker)), "value")
    if spec is None or spec.budget != marker:
        return None
    spec_zero = classify(template.replace("@@VALUE@@", "0"), "value")
    if spec_zero is None or spec_zero.budget != 0:
        return None
    return spec_zero

"""Search affine restrictions of a multi-output Boolean specification.

For x = A y + b, composing a circuit for f with a circuit for x gives
C(f restricted to x) <= C(f) + C(x). A constructed gate count for x therefore
transfers a lower bound back to f. Truth and care are pulled back together.
"""

import argparse
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path
import subprocess


@dataclass(frozen=True)
class AffineMap:
    parameters: int
    # Each term is (XOR of parameters selected by mask, optional constant 1).
    terms: tuple[tuple[int, int], ...]

    def __post_init__(self):
        if self.parameters < 0 or any(
            mask < 0 or mask.bit_length() > self.parameters or offset not in (0, 1)
            for mask, offset in self.terms
        ):
            raise ValueError("affine term is outside the parameter space")

    def evaluate(self, row):
        if row < 0 or row.bit_length() > self.parameters:
            raise ValueError("affine assignment is outside the parameter space")
        return sum((((mask & row).bit_count() % 2) ^ offset) << axis
                   for axis, (mask, offset) in enumerate(self.terms))

    def reparameterize(self, inner):
        """Return self ∘ inner over GF(2); dimensions are independent of table size."""
        if len(inner.terms) != self.parameters:
            raise ValueError("incompatible affine dimensions")
        terms = []
        for original_mask, offset in self.terms:
            mask = 0
            while original_mask:
                bit = original_mask & -original_mask
                next_mask, next_offset = inner.terms[bit.bit_length() - 1]
                mask ^= next_mask
                offset ^= next_offset
                original_mask ^= bit
            terms.append((mask, offset))
        return AffineMap(inner.parameters, tuple(terms))

    def substitution_cost(self, basis):
        """Upper bound from shared parity signals and optional NOT gates."""
        masks = {mask for mask, _ in self.terms if mask}
        # A free-complement XOR takes three AND gates. With counted NOT, use
        # (a OR b) AND NOT(a AND b): four gates for OR and three for the rest.
        xor_cost = 3 if basis == "free-complement" else 7
        cost = xor_cost * sum(mask.bit_count() - 1 for mask in masks)
        if basis == "counted-not":
            cost += len({mask for mask, offset in self.terms if mask and offset})
        return cost

    def pullback(self, targets):
        rows = [self.evaluate(row) for row in range(1 << self.parameters)]
        return [
            (sum(((truth >> source) & 1) << row for row, source in enumerate(rows)),
             sum(((care >> source) & 1) << row for row, source in enumerate(rows)))
            for truth, care in targets
        ]


def affine_slices(inputs, arity):
    """Eliminate one variable as a constant or an affine function of retained inputs."""
    for removed in range(inputs):
        identity = [(1 << axis, 0) for axis in range(inputs - 1)]
        for size in range(arity + 1):
            for indices in combinations(range(inputs - 1), size):
                mask = sum(1 << axis for axis in indices)
                for offset in (0, 1):
                    terms = identity[:removed] + [(mask, offset)] + identity[removed:]
                    yield removed, AffineMap(inputs - 1, tuple(terms))


def solve(exe, inputs, targets, basis, budget, conflicts, timeout):
    command = [str(exe), "--multi-output", "--n", str(inputs), "--basis", basis,
               "--max", str(budget), "--conflict-limit", str(conflicts)]
    for truth, care in targets:
        command.extend(("--target", f"{truth:x}/{care:x}"))
    process = subprocess.run(command, check=True, capture_output=True, text=True, timeout=timeout)
    return json.loads(process.stdout)


def search(args, targets):
    original = None
    if args.audit:
        original = solve(args.exe, args.n, targets, args.basis, args.max_gates,
                         args.conflicts, args.timeout)
    best = None
    queried = {}
    tested = 0
    for removed, mapping in affine_slices(args.n, args.arity):
        restricted = tuple(mapping.pullback(targets))
        if restricted not in queried:
            queried[restricted] = solve(args.exe, mapping.parameters, restricted, args.basis,
                                         args.max_gates, args.conflicts, args.timeout)
        result = queried[restricted]
        cost = mapping.substitution_cost(args.basis)
        lower = max(0, result["lower_bound"] - cost)
        candidate = {
            "removed_input": removed, "terms": mapping.terms, "substitution_gates": cost,
            "restricted_targets": [[f"{truth:x}", f"{care:x}"] for truth, care in restricted],
            "restricted_status": result["final"], "restricted_lower_bound": result["lower_bound"],
            "transferred_lower_bound": lower,
        }
        if best is None or lower > best["transferred_lower_bound"]:
            best = candidate
        tested += 1
        if original and original["final"] == "SAT" and lower > original["steps"]:
            raise ValueError(f"counterexample to the restriction transfer: {candidate}")
    return {"inputs": args.n, "basis": args.basis, "slices": tested,
            "distinct_queries": len(queried), "best": best, "original_audit": original}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path, help="native synsat_synth_cli executable")
    parser.add_argument("--n", required=True, type=int)
    parser.add_argument("--target", action="append", required=True, help="HEX[/CARE]")
    parser.add_argument("--basis", default="free-complement", choices=("free-complement", "counted-not"))
    parser.add_argument("--arity", type=int, default=2, help="maximum variables XORed into one input")
    parser.add_argument("--max-gates", type=int, required=True)
    parser.add_argument("--conflicts", type=int, default=0, help="per-budget conflict limit")
    parser.add_argument("--timeout", type=float, default=30, help="per-query timeout in seconds")
    parser.add_argument("--audit", action="store_true", help="compare transferred bounds to the original witness")
    args = parser.parse_args()
    if not 1 <= args.n <= 6 or min(args.arity, args.max_gates, args.conflicts) < 0 or args.timeout <= 0:
        parser.error("expected 1–6 inputs and nonnegative search limits with a positive timeout")
    full = (1 << (1 << args.n)) - 1
    targets = []
    for raw in args.target:
        try:
            truth, separator, care = raw.partition("/")
            target = (int(truth, 16), int(care, 16) if separator else full)
            if any(bits < 0 or bits > full for bits in target):
                raise ValueError("table has bits outside the input space")
        except ValueError as error:
            parser.error(f"invalid target {raw!r}: {error}")
        targets.append(target)
    print(json.dumps(search(args, targets), indent=2))


if __name__ == "__main__":
    main()

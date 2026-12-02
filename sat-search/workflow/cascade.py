"""Bounded constructive and SynSat stages for classified desk problems."""

import argparse
from dataclasses import asdict, dataclass
from itertools import combinations
from pathlib import Path
import sys

from classify import CircuitSpec
from common import SAT, read_json, write_json


@dataclass(frozen=True)
class Witness:
    gates: tuple[tuple[str, tuple[int, ...]], ...]
    output: int

    @classmethod
    def decode(cls, record):
        return cls(tuple((op, tuple(ins)) for op, ins in record["gates"]), record["output"])


def check_witness(spec, witness):
    """Independently evaluate every promise row with the upstream list semantics.

    An index that is not yet present reads false, even if a later gate writes
    that index. The root definitions impose no earlier-wire side condition.
    """
    if len(witness.gates) > spec.budget or type(witness.output) is not int or witness.output < 0:
        return False
    allowed = {"and", "or", "not"} if spec.basis == "FanInTwo" else {"and", "or"}
    for op, inputs in witness.gates:
        if op not in allowed or len(inputs) > 2 or any(type(i) is not int or i < 0 for i in inputs):
            return False
    for mask, expected in spec.rows:
        wires = [bool(mask & (1 << i)) for i in range(spec.inputs)]
        for op, inputs in witness.gates:
            args = [wires[i] if i < len(wires) else False for i in inputs]
            if op == "and":
                value = all(args)
            elif op == "or":
                value = any(args)
            else:
                value = not (args and args[0])
            wires.append(value)
        actual = wires[witness.output] if witness.output < len(wires) else False
        if actual != expected:
            return False
    return True


def construct(spec):
    """Try a projection, a constant, or an OR of ANDs on the promise rows."""
    for wire in range(spec.inputs + 1):
        candidate = Witness((), wire)
        if check_witness(spec, candidate):
            return candidate
    if spec.budget == 0:
        return None
    candidate = Witness((("and", ()),), spec.inputs)
    if check_witness(spec, candidate):
        return candidate
    positive = [mask for mask, target in spec.rows if target]
    if not positive:
        return None
    gates = []
    terms = []
    # Singleton rows subsume pairs containing the same input.
    singleton = {mask for mask in positive if mask.bit_count() == 1}
    for mask in positive:
        if mask.bit_count() == 2 and any(mask & bit for bit in singleton):
            continue
        inputs = tuple(i for i in range(spec.inputs) if mask & (1 << i))
        if len(inputs) == 1:
            terms.append(inputs[0])
        else:
            terms.append(spec.inputs + len(gates))
            gates.append(("and", inputs))
    output = terms[0]
    for term in terms[1:]:
        gates.append(("or", (output, term)))
        output = spec.inputs + len(gates) - 1
    candidate = Witness(tuple(gates), output)
    return candidate if check_witness(spec, candidate) else None


def monotone_conflict(spec):
    if spec.basis != "Monotone2":
        return None
    positive = {mask for mask, target in spec.rows if target}
    # The only supported promise rows have one or two set bits.
    for upper, target in spec.rows:
        if target:
            continue
        first = upper & -upper
        for lower in (first, upper ^ first):
            if lower in positive:
                return lower, upper
    return None


def exact_sat(spec):
    """Encode <= budget gates on the classified promise, using one SynSat worker."""
    n, budget, rows = spec.inputs, spec.budget, spec.rows
    width = n + budget
    # Bound key and clause allocation before building the explicit encoding.
    if (width + 1 + 4 * budget * (width + 1) ** 2) * len(rows) > 1_500_000:
        return {"status": "open", "reason": "SAT encoding allocation cap"}
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool

    adapter = str(Path(__file__).resolve().parents[2] / "synsat" / "bindings")
    if adapter not in sys.path:
        sys.path.insert(0, adapter)
    from synsat_adapter import SynSatSolver

    pool = IDPool()
    clauses = []
    missing = width  # fixed false even after all gate slots have been filled

    def value(wire, row):
        return pool.id(("v", wire, row))

    for r, (mask, _) in enumerate(rows):
        clauses.append([-value(missing, r)])
        for i in range(n):
            var = value(i, r)
            clauses.append([var if mask & (1 << i) else -var])
    choices = []
    for wire in range(n, width):
        available = [*range(wire), missing]
        # Repeated binary inputs reduce to copies. OR with missing implements a copy.
        # An empty OR is false, already obtainable by reading the missing wire twice.
        options = [("and", ()), ("or", (missing, missing))]
        for a, b in combinations(available, 2):
            options.extend((("and", (a, b)), ("or", (a, b))))
        if spec.basis == "FanInTwo":
            options.extend(("not", (a,)) for a in available)
        selectors = {}
        for j, (op, inputs) in enumerate(options):
            select = pool.id(("c", wire, j))
            selectors[select] = (op, inputs)
            for r in range(len(rows)):
                z = value(wire, r)
                if not inputs:
                    clauses.append([-select, z])
                    continue
                x = value(inputs[0], r)
                if op == "not":
                    clauses.extend(([-select, z, x], [-select, -z, -x]))
                    continue
                y = value(inputs[1], r)
                if op == "and":
                    clauses.extend(([-select, -z, x], [-select, -z, y], [-select, z, -x, -y]))
                else:
                    clauses.extend(([-select, z, -x], [-select, z, -y], [-select, -z, x, y]))
        clauses.append(list(selectors))
        clauses.extend(CardEnc.atmost(list(selectors), 1, vpool=pool, encoding=EncType.seqcounter).clauses)
        choices.append(selectors)
    outputs = {pool.id(("out", w)): w for w in range(width + 1)}
    clauses.append(list(outputs))
    for select, wire in outputs.items():
        for r, (_, target) in enumerate(rows):
            var = value(wire, r)
            clauses.append([-select, var if target else -var])
    with SynSatSolver(bootstrap_with=clauses, pool=pool, n_inputs=n) as solver:
        verdict = solver.solve()
        if verdict is not True:
            return {"status": "solver-unsat" if verdict is False else "open", "method": "synsat"}
        model = {literal for literal in solver.get_model() if literal > 0}
    output = next(wire for select, wire in outputs.items() if select in model)
    gates = tuple(next(gate for select, gate in selectors.items() if select in model) for selectors in choices)
    # Later gates cannot affect the output under the upstream evaluation order.
    if output != missing:
        gates = gates[:max(0, output - n + 1)]
    return {"status": "candidate", "method": "synsat", "witness": asdict(Witness(gates, output))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    spec = CircuitSpec(**read_json(args.request))
    write_json(args.result, exact_sat(spec))


if __name__ == "__main__":
    main()

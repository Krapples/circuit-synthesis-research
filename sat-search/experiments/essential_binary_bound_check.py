"""Replay stored verified synthesis witnesses against the binary-gate support bound."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
from time import perf_counter

from synthesis_cases import Witness, corpus, essential, truth_table


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_INPUT = ROOT / "results" / "synthesis_ablation.jsonl"
DEFAULT_OUTPUT = ROOT / "results" / "essential_binary_bound_check.json"
WEIGHTED_SCHEDULES = {
    "unit_binary_free_not": {"and": 1, "or": 1, "not": 0, "binary_floor": 1},
    "asymmetric_binary": {"and": 2, "or": 3, "not": 0, "binary_floor": 2},
    "counted_not": {"and": 1, "or": 1, "not": 1, "binary_floor": 1},
}


def weighted_gate_cost(witness, schedule):
    costs = (schedule["and"], schedule["or"], schedule["not"])
    return sum(costs[op] for op, _, _ in witness.gates)


def wire_tables(n, witness):
    rows = 1 << n
    full = (1 << rows) - 1
    wires = [sum(1 << row for row in range(rows) if row >> bit & 1) for bit in range(n)]
    for slot, (op, left, right) in enumerate(witness.gates):
        if (not 0 <= left <= right < len(wires) or op not in (0, 1, 2)
                or (op == 2) != (left == right)):
            raise ValueError(f"invalid gate at slot {slot}: {(op, left, right)}")
        a, b = wires[left], wires[right]
        wires.append(a & b if op == 0 else a | b if op == 1 else full ^ a)
    return wires


def dependency_cone_mask(n, witness, output):
    cone = 1 << output
    pending = [output]
    while pending:
        wire = pending.pop()
        if wire < n:
            continue
        op, left, right = witness.gates[wire - n]
        reads = (left,) if op == 2 else (left, right)
        for read in reads:
            bit = 1 << read
            if not cone & bit:
                cone |= bit
                pending.append(read)
    return cone


def binary_gate_output_mask(n, witness):
    return sum(
        (1 << (n + slot)) if op != 2 else 0
        for slot, (op, _, _) in enumerate(witness.gates)
    )


def cone_is_read_closed(n, witness, cone):
    for slot, (op, left, right) in enumerate(witness.gates):
        if not (cone >> (n + slot) & 1):
            continue
        reads = (left,) if op == 2 else (left, right)
        if any(not (cone >> read & 1) for read in reads):
            return False
    return True


def essential_mask(n, table):
    support = 0
    for bit in range(n):
        if any(((table >> row) & 1) != ((table >> (row ^ (1 << bit))) & 1)
               for row in range(1 << n)):
            support |= 1 << bit
    return support


def partial_essential_mask(n, labels):
    support = 0
    for bit in range(n):
        if any(
            ((row ^ (1 << bit)) in labels and labels[row ^ (1 << bit)] != value)
            for row, value in labels.items()
        ):
            support |= 1 << bit
    return support


def multi_output_control(n, witness, outputs):
    supports = wire_tables(n, witness)
    union_support = 0
    for output in outputs:
        union_support |= essential_mask(n, supports[output])
    binary_gates = len(witness.gates) - sum(op == 2 for op, _, _ in witness.gates)
    slack = len(outputs) + binary_gates - union_support.bit_count()
    if slack < 0:
        raise AssertionError(f"multi-output support violation for synthetic outputs {outputs}")
    weighted = {}
    for name, schedule in WEIGHTED_SCHEDULES.items():
        cost = weighted_gate_cost(witness, schedule)
        required = schedule["binary_floor"] * max(0, union_support.bit_count() - len(outputs))
        weighted_slack = cost - required
        if weighted_slack < 0:
            raise AssertionError(f"weighted multi-output support violation for {name}, outputs {outputs}")
        weighted[name] = {"cost": cost, "required": required, "slack": weighted_slack}
    return {
        "outputs": outputs,
        "binary_gates": binary_gates,
        "essential_inputs": union_support.bit_count(),
        "slack": slack,
        "weighted_costs": weighted,
    }


def closed_set_control():
    n = 3
    witness = Witness(((0, 0, 1), (1, 0, 2)), 3)
    table = truth_table(n, witness)
    cone = dependency_cone_mask(n, witness, witness.output)
    if not cone_is_read_closed(n, witness, cone):
        raise AssertionError("closed-set control cone omits a gate operand")
    support = essential_mask(n, table).bit_count()
    local_binary_gates = (binary_gate_output_mask(n, witness) & cone).bit_count()
    global_binary_gates = sum(op != 2 for op, _, _ in witness.gates)
    local_bound = 1 + local_binary_gates
    global_bound = 1 + global_binary_gates
    if support > local_bound or local_bound >= global_bound:
        raise AssertionError("closed-set control did not give a strict sound bound")
    return {
        "output_wire": witness.output,
        "closed_wires": [wire for wire in range(n + len(witness.gates)) if cone >> wire & 1],
        "essential_inputs": support,
        "binary_gates_in_closed_set": local_binary_gates,
        "global_binary_gates": global_binary_gates,
        "local_bound": local_bound,
        "global_bound": global_bound,
        "strict_improvement": global_bound - local_bound,
    }


def main():
    started = perf_counter()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=DEFAULT_INPUT)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()

    cases = {case.name: case for case in corpus()}
    rows = [json.loads(line) for line in args.input.read_text(encoding="utf-8").splitlines()]
    support = {
        row["case"]: row["bounds"]["support"]
        for row in rows
        if row.get("kind") == "analytical" and row.get("status") == "OK"
    }
    if len(cases) != 100:
        raise ValueError(f"expected 100 corpus cases, got {len(cases)}")

    stats = defaultdict(lambda: {"cases": set(), "witnesses": 0, "corpus_constructions": 0,
                                 "stored_witnesses": 0, "tight": 0, "min_slack": None,
                                 "binary_gates": 0, "not_gates": 0})
    basis_stats = defaultdict(lambda: {"witnesses": 0, "tight": 0, "min_slack": None,
                                       "binary_gates": 0, "not_gates": 0})
    multi_stats = {
        output_count: {
            "circuits": 0,
            "output_sets": 0,
            "tight": 0,
            "min_slack": None,
            "closed_set_checks": 0,
            "closed_set_tight": 0,
            "closed_set_min_slack": None,
            "strict_improvements": 0,
            "binary_gates_excluded": 0,
        }
        for output_count in (2, 3)
    }
    weighted_stats = {
        name: {
            "single_output_checks": 0,
            "single_output_tight": 0,
            "single_output_min_slack": None,
            "multi_output_subsets": {
                str(r): {"checks": 0, "tight": 0, "min_slack": None}
                for r in (2, 3)
            },
        }
        for name in WEIGHTED_SCHEDULES
    }
    partial_support_inclusions_checked = 0

    def check_multi_output(case, witness, binary_gates, gate_costs):
        supports = [essential_mask(case.n, table) for table in wire_tables(case.n, witness)]
        cones = [
            dependency_cone_mask(case.n, witness, output)
            for output in range(len(supports))
        ]
        if any(not cone_is_read_closed(case.n, witness, cone) for cone in cones):
            raise AssertionError(f"a dependency cone is not read-closed for {case.name}")
        binary_output_mask = binary_gate_output_mask(case.n, witness)
        for output_count, values in multi_stats.items():
            if len(supports) < output_count:
                continue
            values["circuits"] += 1
            for selected in combinations(range(len(supports)), output_count):
                union_support = 0
                for output in selected:
                    union_support |= supports[output]
                slack = output_count + binary_gates - union_support.bit_count()
                if slack < 0:
                    raise AssertionError(
                        f"multi-output support violation for {case.name}: {output_count} outputs, "
                        f"{union_support.bit_count()} essential inputs, {binary_gates} binary gates"
                    )
                values["output_sets"] += 1
                values["tight"] += int(slack == 0)
                values["min_slack"] = slack if values["min_slack"] is None else min(values["min_slack"], slack)
                cone = 0
                for output in selected:
                    cone |= cones[output]
                # A union of individually read-closed cones remains read-closed.
                local_binary_gates = (binary_output_mask & cone).bit_count()
                local_slack = output_count + local_binary_gates - union_support.bit_count()
                if local_slack < 0:
                    raise AssertionError(
                        f"closed-set support violation for {case.name}: {output_count} outputs, "
                        f"{union_support.bit_count()} essential inputs, {local_binary_gates} "
                        "binary gates in dependency cone"
                    )
                values["closed_set_checks"] += 1
                values["closed_set_tight"] += int(local_slack == 0)
                values["closed_set_min_slack"] = (
                    local_slack if values["closed_set_min_slack"] is None
                    else min(values["closed_set_min_slack"], local_slack)
                )
                values["strict_improvements"] += int(local_binary_gates < binary_gates)
                values["binary_gates_excluded"] += binary_gates - local_binary_gates
                for name, schedule in WEIGHTED_SCHEDULES.items():
                    weighted_slack = gate_costs[name] - schedule["binary_floor"] * max(
                        0, union_support.bit_count() - output_count
                    )
                    if weighted_slack < 0:
                        raise AssertionError(
                            f"weighted multi-output support violation for {case.name}: {name}, "
                            f"{output_count} outputs, {union_support.bit_count()} essential inputs"
                        )
                    summary = weighted_stats[name]["multi_output_subsets"][str(output_count)]
                    summary["checks"] += 1
                    summary["tight"] += int(weighted_slack == 0)
                    summary["min_slack"] = (
                        weighted_slack if summary["min_slack"] is None
                        else min(summary["min_slack"], weighted_slack)
                    )

    def record(case, basis, witness, source):
        nonlocal partial_support_inclusions_checked
        gates = witness.gates
        total_gates = len(gates)
        not_gates = sum(op == 2 for op, _, _ in gates)
        binary_gates = total_gates - not_gates
        table = truth_table(case.n, witness)
        if table & case.known != case.truth:
            raise ValueError(f"witness fails independent replay for {case.name} ({source})")
        labels = case.labels()
        partial_support_mask = partial_essential_mask(case.n, labels)
        partial_essential_count = essential(case.n, labels)
        if partial_support_mask.bit_count() != partial_essential_count:
            raise ValueError(f"partial support computation mismatch for {case.name}")
        if partial_essential_count != case.n:
            raise ValueError(
                f"partial corpus support changed for {case.name}: "
                f"{partial_essential_count} of {case.n}"
            )
        semantic_support_mask = essential_mask(case.n, table)
        semantic_essential_count = semantic_support_mask.bit_count()
        if partial_support_mask & ~semantic_support_mask:
            raise ValueError(
                f"partial support is not included in full circuit support for {case.name}"
            )
        partial_support_inclusions_checked += 1
        support_minus_one = partial_essential_count - 1
        if case.name in support and support[case.name] != support_minus_one:
            raise ValueError(f"support record mismatch for {case.name}")
        semantic_support_minus_one = semantic_essential_count - 1
        slack = binary_gates - semantic_support_minus_one
        if slack < 0:
            raise AssertionError(
                f"binary-gate support violation for {case.name}: {binary_gates} binary gates, "
                f"{semantic_essential_count} semantic essential inputs"
            )
        gate_costs = {
            name: weighted_gate_cost(witness, schedule)
            for name, schedule in WEIGHTED_SCHEDULES.items()
        }
        for name, schedule in WEIGHTED_SCHEDULES.items():
            weighted_slack = gate_costs[name] - schedule["binary_floor"] * max(
                0, semantic_essential_count - 1
            )
            if weighted_slack < 0:
                raise AssertionError(f"weighted single-output support violation for {case.name}: {name}")
            summary = weighted_stats[name]
            summary["single_output_checks"] += 1
            summary["single_output_tight"] += int(weighted_slack == 0)
            summary["single_output_min_slack"] = (
                weighted_slack if summary["single_output_min_slack"] is None
                else min(summary["single_output_min_slack"], weighted_slack)
            )
        check_multi_output(case, witness, binary_gates, gate_costs)

        family = stats[case.family]
        family["cases"].add(case.name)
        family["witnesses"] += 1
        family["corpus_constructions"] += int(source == "corpus")
        family["stored_witnesses"] += int(source == "stored")
        family["tight"] += int(slack == 0)
        family["min_slack"] = slack if family["min_slack"] is None else min(family["min_slack"], slack)
        family["binary_gates"] += binary_gates
        family["not_gates"] += not_gates

        basis_summary = basis_stats[basis]
        basis_summary["witnesses"] += 1
        basis_summary["tight"] += int(slack == 0)
        basis_summary["min_slack"] = (
            slack if basis_summary["min_slack"] is None else min(basis_summary["min_slack"], slack)
        )
        basis_summary["binary_gates"] += binary_gates
        basis_summary["not_gates"] += not_gates
        return semantic_essential_count, binary_gates, not_gates, slack

    for case in cases.values():
        if any(op == 2 for op, _, _ in case.witness.gates):
            raise ValueError(f"non-monotone construction witness in monotone corpus: {case.name}")
        record(case, "mono", case.witness, "corpus")

    checked = 0
    for row in rows:
        if row.get("kind") != "job" or row.get("verified") is not True:
            continue

        case = cases[row["case"]]
        gate_rows = tuple(tuple(map(int, gate)) for gate in row["witness"]["gates"])
        witness = Witness(gate_rows, int(row["witness"]["output"]))
        total_gates = len(gate_rows)
        not_gates = sum(op == 2 for op, _, _ in gate_rows)
        if total_gates != row["gates"] or not_gates != row["not_gates"]:
            raise ValueError(f"gate-count metadata mismatch for {case.name} ({row['basis']}, {row['configuration']})")
        if row["family"] != case.family or row["n"] != case.n:
            raise ValueError(f"case metadata mismatch for {case.name}")
        record(case, row["basis"], witness, "stored")
        checked += 1

    if checked != 583:
        raise ValueError(f"expected 583 stored verified witnesses, checked {checked}")

    try:
        input_label = args.input.resolve().relative_to(ROOT.parent).as_posix()
    except ValueError:
        input_label = str(args.input)
    controls = []
    unary_not = tuple(
        (2, 0 if j == 0 else 1 + j - 1, 0 if j == 0 else 1 + j - 1)
        for j in range(5)
    )
    controls.append(("five_NOT_chain", 1, Witness(unary_not, 5)))
    controls.append(("two_NOTs_between_binary_gates", 3,
                     Witness(((0, 0, 1), (2, 3, 3), (2, 2, 2), (1, 4, 5)), 6)))
    checked_controls = []
    for name, n, witness in controls:
        table = truth_table(n, witness)
        labels = {x: bool(table >> x & 1) for x in range(1 << n)}
        essential_count = essential(n, labels)
        not_gates = sum(op == 2 for op, _, _ in witness.gates)
        binary_gates = len(witness.gates) - not_gates
        slack = binary_gates - essential_count + 1
        if slack < 0:
            raise AssertionError(f"binary-gate support violation in synthetic control {name}")
        weighted_costs = {}
        for schedule_name, schedule in WEIGHTED_SCHEDULES.items():
            cost = weighted_gate_cost(witness, schedule)
            required = schedule["binary_floor"] * max(0, essential_count - 1)
            weighted_slack = cost - required
            if weighted_slack < 0:
                raise AssertionError(
                    f"weighted single-output support violation in synthetic control {name}: "
                    f"{schedule_name}"
                )
            weighted_costs[schedule_name] = {
                "cost": cost,
                "required": required,
                "slack": weighted_slack,
            }
        checked_controls.append({
            "name": name,
            "gates": len(witness.gates),
            "not_gates": not_gates,
            "essential_inputs": essential_count,
            "binary_gates": binary_gates,
            "slack": slack,
            "weighted_costs": weighted_costs,
        })
    multi_controls = [
        multi_output_control(2, Witness((), 0), [0, 1]),
        multi_output_control(3, Witness(((0, 0, 1),), 3), [3, 2]),
        multi_output_control(3, Witness((), 0), [0, 1, 2]),
    ]

    result = {
        "schema": "essential-binary-bound-check/4",
        "input": input_label,
        "cases": len(cases),
        "stored_support_records": len(support),
        "partial_support_inclusions_checked": partial_support_inclusions_checked,
        "corpus_constructions_replayed": len(cases),
        "stored_verified_witnesses_replayed": checked,
        "all_witnesses_replayed": len(cases) + checked,
        "violations": 0,
        "multi_output_subsets": {str(r): values for r, values in multi_stats.items()},
        "synthetic_NOT_controls": checked_controls,
        "synthetic_multi_output_controls": multi_controls,
        "synthetic_closed_set_control": closed_set_control(),
        "weighted_cost_schedules": {
            name: {"costs": schedule, **weighted_stats[name]}
            for name, schedule in WEIGHTED_SCHEDULES.items()
        },
        "families": {
            name: {**values, "cases": len(values["cases"])}
            for name, values in sorted(stats.items())
        },
        "bases": {name: values for name, values in sorted(basis_stats.items())},
        "elapsed_seconds": round(perf_counter() - started, 3),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

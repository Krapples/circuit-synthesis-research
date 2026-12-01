"""Replay stored verified synthesis witnesses against the binary-gate support bound."""

import argparse
from collections import defaultdict
import json
from pathlib import Path

from synthesis_cases import Witness, corpus, essential, truth_table


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_INPUT = ROOT / "results" / "synthesis_ablation.jsonl"
DEFAULT_OUTPUT = ROOT / "results" / "essential_binary_bound_check.json"


def main():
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

    def record(case, basis, witness, source):
        gates = witness.gates
        total_gates = len(gates)
        not_gates = sum(op == 2 for op, _, _ in gates)
        binary_gates = total_gates - not_gates
        table = truth_table(case.n, witness)
        if table & case.known != case.truth:
            raise ValueError(f"witness fails independent replay for {case.name} ({source})")
        essential_count = essential(case.n, case.labels())
        if essential_count != case.n:
            raise ValueError(f"corpus support changed for {case.name}: {essential_count} of {case.n}")
        support_minus_one = essential_count - 1
        if case.name in support and support[case.name] != support_minus_one:
            raise ValueError(f"support record mismatch for {case.name}")
        slack = binary_gates - support_minus_one
        if slack < 0:
            raise AssertionError(
                f"binary-gate support violation for {case.name}: {binary_gates} binary gates, "
                f"{essential_count} essential inputs"
            )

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
        return essential_count, binary_gates, not_gates, slack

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
        checked_controls.append({
            "name": name,
            "gates": len(witness.gates),
            "not_gates": not_gates,
            "essential_inputs": essential_count,
            "binary_gates": binary_gates,
            "slack": slack,
        })

    result = {
        "schema": "essential-binary-bound-check/1",
        "input": input_label,
        "cases": len(cases),
        "stored_support_records": len(support),
        "corpus_constructions_replayed": len(cases),
        "stored_verified_witnesses_replayed": checked,
        "all_witnesses_replayed": len(cases) + checked,
        "violations": 0,
        "synthetic_NOT_controls": checked_controls,
        "families": {
            name: {**values, "cases": len(values["cases"])}
            for name, values in sorted(stats.items())
        },
        "bases": {name: values for name, values in sorted(basis_stats.items())},
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

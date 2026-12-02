"""Paired baseline/opt-in benchmark for the essential-support component bound."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import statistics
import subprocess
from time import perf_counter


ROOT = Path(__file__).resolve().parents[2]
DEFAULT_BINARY = ROOT / "sat-search" / "native" / "experimental_cdcl" / "build" / "Release" / "synsat_synth_cli.exe"
FULL6 = (1 << 64) - 1


def conjunction(variables, inputs=6):
    truth = 0
    for row in range(1 << inputs):
        if row & variables == variables:
            truth |= 1 << row
    care = (1 << (1 << inputs)) - 1
    return truth, care


def make_cases():
    disjoint = [conjunction(0b000111), conjunction(0b111000)]
    overlapping = [conjunction(0b000111), conjunction(0b011100), conjunction(0b110000)]
    upper_input_rows = sum(1 << row for row in range(0, 64, 8))
    partial_disjoint = [(0x80, 0xFF), (1 << 56, upper_input_rows)]
    and01 = conjunction(0b000011)
    or01 = (and01[0] | 0xAAAAAAAAAAAAAAAA, FULL6)
    return {
        "disjoint_complete": disjoint,
        "overlapping_complete": overlapping,
        "disjoint_partial": partial_disjoint,
        "clique_dominated": [and01, or01],
        "single_component_control": [conjunction(0b111111)],
    }


def invoke(binary, family, targets, basis, max_gates, conflicts, component):
    command = [str(binary), "--multi-output", "--n", "6", "--max", str(max_gates),
               "--basis", basis, "--conflict-limit", str(conflicts)]
    for truth, care in targets:
        command.extend(("--target", f"{truth:016x}/{care:016x}"))
    if component:
        command.extend(("--component-support-bound", "true"))
    started = perf_counter()
    completed = subprocess.run(command, capture_output=True, text=True, check=True)
    elapsed = perf_counter() - started
    result = json.loads(completed.stdout)
    result.update(family=family, mode="component" if component else "baseline",
                  wall_seconds=elapsed)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=DEFAULT_BINARY)
    parser.add_argument("--repetitions", type=int, default=3)
    parser.add_argument("--max-gates", type=int, default=6)
    parser.add_argument("--conflict-limit", type=int, default=200000)
    parser.add_argument("--output", type=Path, default=ROOT / "sat-search" / "results" / "multi_component_bound_bench.json")
    args = parser.parse_args()
    if args.repetitions < 1 or not args.binary.is_file():
        parser.error("repetitions must be positive and --binary must exist")

    rows = []
    for repeat in range(args.repetitions):
        for family, targets in make_cases().items():
            for basis in ("free-complement", "counted-not"):
                pair = [invoke(args.binary, family, targets, basis, args.max_gates,
                               args.conflict_limit, component) for component in (False, True)]
                baseline, improved = pair
                rows.extend(pair)
                improved["excluded_budgets"] = max(
                    0, improved["initial_lower_bound"] - baseline["initial_lower_bound"]
                )

    summary = {}
    for mode in ("baseline", "component"):
        selected = [row for row in rows if row["mode"] == mode]
        summary[mode] = {
            "instances": len(selected),
            "solved": sum(row["final"] == "SAT" for row in selected),
            "unknown": sum(row["final"] == "UNKNOWN" for row in selected),
            "sat_calls": sum(row["sat_calls"] for row in selected),
            "conflicts": sum(row["conflicts"] for row in selected),
            "runtime_seconds_total": round(sum(row["wall_seconds"] for row in selected), 6),
            "runtime_seconds_median": round(statistics.median(row["wall_seconds"] for row in selected), 6),
        }
    paired = defaultdict(lambda: {"excluded_budgets": 0, "sat_calls_saved": 0,
                                 "conflicts_saved": 0, "runtime_delta_seconds": 0.0})
    for i in range(0, len(rows), 2):
        baseline, improved = rows[i], rows[i + 1]
        key = f"{baseline['family']}:{baseline['basis']}"
        record = paired[key]
        record["excluded_budgets"] += improved["excluded_budgets"]
        record["sat_calls_saved"] += baseline["sat_calls"] - improved["sat_calls"]
        record["conflicts_saved"] += baseline["conflicts"] - improved["conflicts"]
        record["runtime_delta_seconds"] += baseline["wall_seconds"] - improved["wall_seconds"]
    result = {
        "schema": "multi-component-bound-bench/1",
        "question": "Does the opt-in essential-support component lower bound reduce native multi-output SAT search?",
        "binary": str(args.binary),
        "repetitions": args.repetitions,
        "max_gates": args.max_gates,
        "conflict_limit_per_sat_call": args.conflict_limit,
        "families": list(make_cases()),
        "summary": summary,
        "paired_deltas": {key: {**value, "runtime_delta_seconds": round(value["runtime_delta_seconds"], 6)}
                          for key, value in sorted(paired.items())},
        "runs": rows,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"schema": result["schema"], "summary": summary,
                      "paired_deltas": result["paired_deltas"], "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()

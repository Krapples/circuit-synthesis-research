"""Summarize the fixed-seed SynSat free-NOT AIG development screen."""

from __future__ import annotations

import json
import statistics
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESULTS = ROOT / "benchmarks" / "results" / "synsat" / "synsat_aig_dev_20261128"
TARGETS = ("npn4-0116", "npn4-0168", "npn4-016a")
SOLVERS = ("maplechrono", "synsat-lbd", "synsat-size", "synsat-scope")


def read_rows():
    raw_rows = []
    for target in TARGETS:
        paths = [RESULTS / f"baseline_{target}.jsonl"]
        paths += sorted(RESULTS.glob(f"synsat_{target}*.jsonl"))
        for path in paths:
            if not path.exists() or path.name.startswith("proofs_"):
                continue
            with path.open(encoding="utf-8") as source:
                raw_rows.extend(json.loads(line) for line in source if line.strip())
    # Keep the most generous per-query cap when a pilot sample was topped up.
    chosen = {}
    for row in raw_rows:
        key = (row["target"], row["solver"], row["budget"], row["seed"])
        prior = chosen.get(key)
        if prior is None or float(row["timeout_seconds"]) >= float(prior["timeout_seconds"]):
            chosen[key] = row
    return list(chosen.values()), len(raw_rows)


def main():
    rows, raw_runs = read_rows()
    aggregate = {}
    for solver in SOLVERS:
        selected = [row for row in rows if row["solver"] == solver]
        aggregate[solver] = {}
        for boundary, choose in (("below_minimum", lambda row: row["budget"] == row["minimum"] - 1),
                                 ("at_minimum", lambda row: row["budget"] == row["minimum"])):
            part = [row for row in selected if choose(row)]
            resolved = [row for row in part if row["status"] != "UNKNOWN"]
            aggregate[solver][boundary] = {
                "runs": len(part),
                "sat": sum(row["status"] == "SAT" for row in part),
                "unsat": sum(row["status"] == "UNSAT" for row in part),
                "unknown": sum(row["status"] == "UNKNOWN" for row in part),
                "median_wall_seconds_resolved": statistics.median(
                    row["wall_seconds"] for row in resolved) if resolved else None,
                "median_solve_seconds_resolved": statistics.median(
                    row["solve_seconds"] for row in resolved) if resolved else None,
            }
    paired_sat = {}
    for challenger in SOLVERS[1:]:
        pairs = []
        for target in TARGETS:
            base_rows = {(row["budget"], row["seed"]): row for row in rows
                         if row["target"] == target and row["solver"] == "maplechrono"}
            challenge_rows = {(row["budget"], row["seed"]): row for row in rows
                              if row["target"] == target and row["solver"] == challenger}
            for key, base in base_rows.items():
                candidate = challenge_rows.get(key)
                if (candidate and base["budget"] == base["minimum"]
                        and base["status"] == candidate["status"] == "SAT"):
                    pairs.append({"target": target, "budget": base["budget"], "seed": base["seed"],
                                  "baseline_seconds": base["wall_seconds"],
                                  "challenger_seconds": candidate["wall_seconds"],
                                  "speed_ratio_challenger_over_baseline":
                                      candidate["wall_seconds"] / base["wall_seconds"]})
        paired_sat[challenger] = {
            "paired_sat_runs": len(pairs),
            "median_speed_ratio_challenger_over_baseline": statistics.median(
                pair["speed_ratio_challenger_over_baseline"] for pair in pairs) if pairs else None,
            "pairs": pairs,
        }
    summary = {
        "schema": "synsat-aig-npn4-summary/1",
        "grade": "computationally tested development screen; no held-out claim",
        "targets": list(TARGETS),
        "seed_count": 3,
        "timeout_policy": "MapleChrono baseline: 10 s; SynSat: max(10 s, 1.5 x the matched baseline wall time), selecting the most generous rerun for each case",
        "raw_runs": raw_runs,
        "selected_runs": len(rows),
        "aggregate": aggregate,
        "paired_sat_vs_maplechrono": paired_sat,
    }
    path = RESULTS / "summary.json"
    path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"summary_path": str(path.relative_to(ROOT)),
                      "aggregate": aggregate,
                      "paired_sat": {key: {name: value for name, value in record.items() if name != "pairs"}
                                     for key, record in paired_sat.items()}}, indent=2))


if __name__ == "__main__":
    main()

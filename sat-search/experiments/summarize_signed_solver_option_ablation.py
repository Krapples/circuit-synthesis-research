#!/usr/bin/env python3
"""Summarize paired signed solver-option ablations."""
from __future__ import annotations

import argparse
import collections
import json
import math
import statistics
from pathlib import Path
from typing import Any


METRICS = ("clauses", "watcher_clause_fetches", "blocker_hits", "conflicts",
           "restarts", "garbage_collections", "propagations")


def load(path: Path) -> list[dict[str, Any]]:
    rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip()]
    if not rows:
        raise ValueError(f"no paired rows in {path}")
    for row in rows:
        for arm in ("baseline", "treated"):
            result = row[arm]
            if (result.get("final") or {}).get("final") == "SAT" and not result.get("witness_independently_verified"):
                raise ValueError(f"unverified {arm} witness for {row['target']['name']} seed {row['seed']}")
    return rows


def budget_row(arm: dict[str, Any], k: int) -> dict[str, Any]:
    return next((record for record in arm.get("budgets", []) if int(record.get("k", -1)) == k), {})


def summarize(rows: list[dict[str, Any]]) -> dict[str, Any]:
    by_treatment: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for row in rows:
        by_treatment[row["treatment"]].append(row)
    treatments = {}
    for treatment, pair_rows in sorted(by_treatment.items()):
        final_counts = {arm: collections.Counter() for arm in ("baseline", "treated")}
        budget_counts = {arm: collections.Counter() for arm in ("baseline", "treated")}
        metric_totals = {arm: collections.Counter() for arm in ("baseline", "treated")}
        target_times: dict[str, dict[str, list[float]]] = collections.defaultdict(
            lambda: {"baseline": [], "treated": []})
        ratios = []
        process_sum = {"baseline": 0.0, "treated": 0.0}
        for row in pair_rows:
            k = int(row["interest_budget"])
            pair_budget_seconds = {}
            for arm in ("baseline", "treated"):
                result = row[arm]
                final_counts[arm][(result.get("final") or {}).get("final", "MISSING")] += 1
                process_sum[arm] += float(result.get("process_seconds", 0.0) or 0.0)
                budget = budget_row(result, k)
                budget_counts[arm][budget.get("status", "MISSING")] += 1
                if budget:
                    pair_budget_seconds[arm] = float(budget.get("seconds", 0.0) or 0.0)
                    for metric in METRICS:
                        metric_totals[arm][metric] += int(budget.get(metric, 0) or 0)
                    target_times[row["target"]["name"]][arm].append(pair_budget_seconds[arm])
            if pair_budget_seconds.get("baseline", 0) > 0 and pair_budget_seconds.get("treated", 0) > 0:
                ratios.append(pair_budget_seconds["treated"] / pair_budget_seconds["baseline"])
        target_summary = {}
        for target, arms in sorted(target_times.items()):
            target_summary[target] = {
                arm: {"n": len(values), "mean_budget_seconds": round(statistics.mean(values), 6),
                      "median_budget_seconds": round(statistics.median(values), 6)}
                for arm, values in arms.items() if values
            }
        treatments[treatment] = {
            "pairs": len(pair_rows),
            "full_search_final_statuses": {arm: dict(counts) for arm, counts in final_counts.items()},
            "interest_budget_statuses": {arm: dict(counts) for arm, counts in budget_counts.items()},
            "interest_budget_metric_totals": {arm: dict(counts) for arm, counts in metric_totals.items()},
            "interest_budget_times_by_target": target_summary,
            "interest_budget_time_ratio_treated_over_baseline": {
                "n": len(ratios),
                "geometric_mean": round(math.exp(statistics.mean(math.log(value) for value in ratios)), 6)
                if ratios else None,
                "median": round(statistics.median(ratios), 6) if ratios else None,
            },
            "full_process_seconds_sum_not_wall_time": {
                arm: round(value, 6) for arm, value in process_sum.items()
            },
        }
    return {
        "schema": "signed-solver-option-ablation-summary/1",
        "pairs": len(rows),
        "single_seed_blocks": sorted({int(row["seed"]) for row in rows}),
        "target_names": sorted({row["target"]["name"] for row in rows}),
        "unsat_evidence": "solver verdict only; these UNSAT rows have no DRUP certificate",
        "process_time_note": "sum of per-process times, not elapsed experiment wall time",
        "treatments": treatments,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = summarize(load(args.input))
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"output": str(args.output), "pairs": result["pairs"],
                      "treatments": result["treatments"]}, indent=2))


if __name__ == "__main__":
    main()

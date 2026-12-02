#!/usr/bin/env python3
"""Summarize strict-cap paired Percy-like benchmark artifacts."""
from __future__ import annotations

import collections
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / "benchmarks" / "results" / "synsat" / "synsat_percy_frontend_parity_20261201"
RUNS = {
    "npn4-baseline": ("paired-npn4-baseline-strict60.jsonl", "synsat", True),
    "npn4-complexity-bounds": ("paired-npn4-complexity-bounds-strict60.jsonl", "synsat", False),
    "npn4-constructive": ("paired-npn4-constructive-strict60.jsonl", "synsat", False),
    "n5n6-baseline": ("paired-n5n6-baseline.jsonl", "synsat", True),
    "n5n6-complexity-bounds": ("paired-n5n6-complexity-bounds.jsonl", "synsat", False),
    "n5n6-constructive": ("paired-n5n6-constructive.jsonl", "synsat", False),
    "n5n6-recursive-constructive-hard": (
        "paired-n5n6-recursive-hard-strict60.jsonl", "synsat", False),
}


def summarize_arm(rows: list[dict], key: str) -> dict:
    final = collections.Counter()
    budgets = collections.Counter()
    seconds = collections.defaultdict(float)
    conflicts = collections.defaultdict(int)
    propagations = collections.defaultdict(int)
    for row in rows:
        arm = row.get(key) or {}
        result = arm.get("final") or {}
        final[result.get("final", "PROCESS_ERROR")] += 1
        for record in arm.get("budgets", []):
            status = record.get("status", "UNKNOWN")
            budgets[status] += 1
            seconds[status] += float(record.get("seconds", record.get("elapsed", 0)) or 0)
            conflicts[status] += int(record.get("conflicts", 0) or 0)
            propagations[status] += int(record.get("propagations", 0) or 0)
    return {
        "targets": len(rows),
        "final_statuses": dict(sorted(final.items())),
        "aggregate_process_seconds": round(sum(
            float((row.get(key) or {}).get("process_seconds", 0) or 0) for row in rows), 6),
        "independently_verified_witnesses": sum(
            (row.get(key) or {}).get("witness_independently_verified") is True for row in rows),
        "budget_statuses": dict(sorted(budgets.items())),
        "budget_solver_seconds": {name: round(value, 6) for name, value in sorted(seconds.items())},
        "conflicts": dict(sorted(conflicts.items())),
        "propagations": dict(sorted(propagations.items())),
    }


def main() -> None:
    runs = {}
    for name, (filename, synsat_key, has_percy) in RUNS.items():
        rows = [json.loads(line) for line in (RESULTS / filename).read_text(
            encoding="utf-8").splitlines() if line.strip()]
        arms = {"synsat": summarize_arm(rows, synsat_key)}
        if has_percy:
            arms["percy"] = summarize_arm(rows, "percy")
        runs[name] = {"file": filename, "arm_summaries": arms}

    npn_baseline = runs["npn4-baseline"]["arm_summaries"]
    baseline_runs = npn_baseline["synsat"]["targets"]
    old_unsat = npn_baseline["synsat"]["budget_statuses"].get("UNSAT", 0)
    complexity_unsat = runs["npn4-complexity-bounds"]["arm_summaries"]["synsat"][
        "budget_statuses"].get("UNSAT", 0)
    summary = {
        "schema": "percy-like-benchmark-summary/1",
        "cap_policy": "Percy internal 60 s with 5 s cleanup grace; SynSat strict external 60 s",
        "baseline": "SynSat Percy-like v1, exact profile in each run manifest",
        "npn4_unsat_budget_call_difference_vs_baseline": old_unsat - complexity_unsat,
        "runs": runs,
        "n5n6_target_outcomes": {},
    }
    base_path = RESULTS / RUNS["n5n6-baseline"][0]
    constructive_path = RESULTS / RUNS["n5n6-constructive"][0]
    recursive_path = RESULTS / RUNS["n5n6-recursive-constructive-hard"][0]
    by_name = {}
    for filename, key in ((base_path, "baseline"), (constructive_path, "constructive"),
                          (recursive_path, "recursive_constructive")):
        for row in map(json.loads, filename.read_text(encoding="utf-8").splitlines()):
            name = row["target"]["name"]
            item = by_name.setdefault(name, {"n": row["target"]["n"]})
            arm = row.get("synsat") or {}
            final = arm.get("final") or {}
            item[key] = {"status": final.get("final", "PROCESS_ERROR"),
                         "steps": final.get("steps"), "method": final.get("method"),
                         "process_seconds": arm.get("process_seconds"),
                         "witness_independently_verified": arm.get("witness_independently_verified")}
            if key == "baseline" and row.get("percy"):
                item["percy"] = {"status": (row["percy"].get("final") or {}).get("final"),
                                 "steps": (row["percy"].get("final") or {}).get("steps"),
                                 "process_seconds": row["percy"].get("process_seconds"),
                                 "witness_independently_verified": row["percy"].get("witness_independently_verified")}
    summary["n5n6_target_outcomes"] = dict(sorted(by_name.items()))
    output = RESULTS / "benchmark-summary-strict60.json"
    output.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"output": str(output.relative_to(ROOT)),
                      "npn4_baseline": npn_baseline,
                      "npn4_complexity": runs["npn4-complexity-bounds"]["arm_summaries"]["synsat"],
                      "npn4_constructive": runs["npn4-constructive"]["arm_summaries"]["synsat"],
                      "npn4_unsat_call_difference": summary[
                          "npn4_unsat_budget_call_difference_vs_baseline"],
                      "n5n6_targets": len(by_name)}, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Compare the matched cube-off baseline and recorded pre-adaptive six-worker run."""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import statistics

HERE = Path(__file__).resolve().parent


def read_rows(prefix: str) -> dict[str, dict]:
    rows = [json.loads(line) for line in (HERE / f"{prefix}.jsonl").read_text(encoding="utf-8").splitlines()
            if line.strip()]
    mapped = {row["target"]["name"]: row for row in rows}
    if len(mapped) != len(rows):
        raise ValueError(f"{prefix}: duplicate target rows")
    return mapped


def status(row: dict, solver: str) -> str:
    return ((row.get(solver) or {}).get("final") or {}).get("final", "PROCESS_ERROR")


def main() -> None:
    old = read_rows("all220")
    new = read_rows("all220-auto-cubes")
    if old.keys() != new.keys():
        raise ValueError("cube-off and cube-on target sets differ")
    if any(old[name]["target"] != new[name]["target"] for name in old):
        raise ValueError("cube-off and cube-on target definitions differ")

    transitions = Counter((status(old[name], "synsat"), status(new[name], "synsat"))
                          for name in old)
    size_disagreements = [
        {"name": name,
         "cube_off": (old[name]["synsat"].get("final") or {}).get("steps"),
         "auto_cubes": (new[name]["synsat"].get("final") or {}).get("steps")}
        for name in old
        if status(old[name], "synsat") == status(new[name], "synsat") == "SAT"
        and ((old[name]["synsat"].get("final") or {}).get("steps")
             != (new[name]["synsat"].get("final") or {}).get("steps"))
    ]
    old_times = [float(old[name]["synsat"].get("process_seconds", 0) or 0) for name in old]
    new_times = [float(new[name]["synsat"].get("process_seconds", 0) or 0) for name in old]
    ratios = [new[name]["synsat"]["process_seconds"] / old[name]["synsat"]["process_seconds"]
              for name in old
              if old[name]["synsat"].get("process_seconds", 0)
              and new[name]["synsat"].get("process_seconds", 0)]
    jointly_solved = [row for row in new.values()
                      if status(row, "percy") == status(row, "synsat") == "SAT"]
    paired_ratios = [row["synsat"]["process_seconds"] / row["percy"]["process_seconds"]
                     for row in jointly_solved if row["percy"].get("process_seconds", 0) > 0]
    audit = {
        "schema": "synsat-cube-profile-comparison/2",
        "target_count": len(old),
        "synsat_statuses": {
            "cube_off": dict(sorted(Counter(status(row, "synsat") for row in old.values()).items())),
            "recorded_pre_adaptive_auto_cubes": dict(sorted(Counter(status(row, "synsat") for row in new.values()).items())),
        },
        "synsat_status_transitions": {
            f"{before}->{after}": count for (before, after), count in sorted(transitions.items())
        },
        "synsat_process_seconds": {
            "cube_off_sum": round(sum(old_times), 6),
            "recorded_pre_adaptive_auto_cubes_sum": round(sum(new_times), 6),
            "sum_ratio_auto_over_off": round(sum(new_times) / sum(old_times), 6),
            "cube_off_median": round(statistics.median(old_times), 6),
            "recorded_pre_adaptive_auto_cubes_median": round(statistics.median(new_times), 6),
            "median_per_target_ratio_auto_over_off": round(statistics.median(ratios), 6),
            "auto_cubes_faster_targets": sum(ratio < 1 for ratio in ratios),
            "compared_targets_with_process_time": len(ratios),
        },
        "minimum_size_disagreements_on_jointly_solved_targets": size_disagreements,
        "percy_statuses_by_independent_run": {
            "cube_off_pair": dict(sorted(Counter(status(row, "percy") for row in old.values()).items())),
            "recorded_pre_adaptive_auto_cubes_pair": dict(sorted(Counter(status(row, "percy") for row in new.values()).items())),
        },
        "recorded_pre_adaptive_auto_cubes_pair_timing_on_jointly_solved": {
            "targets": len(jointly_solved),
            "percy_median_seconds": round(statistics.median(
                row["percy"]["process_seconds"] for row in jointly_solved), 6),
            "synsat_median_seconds": round(statistics.median(
                row["synsat"]["process_seconds"] for row in jointly_solved), 6),
            "median_synsat_over_percy_ratio": round(statistics.median(paired_ratios), 6),
            "synsat_faster_target_pairs": sum(ratio < 1 for ratio in paired_ratios),
        },
        "scope_note": ("One seed and separate paired batches; Percy is rerun independently, and its timeout "
                       "status/timing may vary slightly between batches."),
    }
    out = HERE / "cube-profile-comparison.json"
    out.write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(audit, indent=2))


if __name__ == "__main__":
    main()

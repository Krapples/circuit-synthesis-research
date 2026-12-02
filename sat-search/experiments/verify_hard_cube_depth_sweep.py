#!/usr/bin/env python3
"""Independently audit the fixed-worker cube-depth sweep on hard NPN4 targets."""
from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import statistics
import sys

ROOT = Path(__file__).resolve().parents[2]
SAT = ROOT / "sat-search"
RESULTS = ROOT / "benchmarks" / "results" / "synsat" / "synsat_cube_depth_hard_npn4_20261202"
BENCHMARKS = ROOT / "benchmarks" / "results" / "synsat"
sys.path.insert(0, str(SAT / "baselines"))
import run_baselines as baselines  # noqa: E402

DEPTHS = (1, 2, 3)


def main() -> int:
    manifest = json.loads((RESULTS / "hard-cube-depth-sweep.manifest.json").read_text(encoding="utf-8"))
    rows = [json.loads(line) for line in (RESULTS / "hard-cube-depth-sweep.jsonl").read_text(
        encoding="utf-8").splitlines() if line.strip()]
    source_manifest_path = (BENCHMARKS / "synsat_cube_workers_hard_npn4_20261202"
                            / "hard-cube-worker-sweep.manifest.json")
    source_manifest = json.loads(source_manifest_path.read_text(encoding="utf-8"))
    source_targets = [{key: value for key, value in target.items() if key != "selection_reason"}
                      for target in source_manifest["targets"]]
    expected_targets = {target["name"]: target for target in source_targets}
    failures: list[dict] = []

    if manifest.get("targets") != source_targets:
        failures.append({"check": "target-set preservation"})
    if manifest.get("cube_workers") != 16 or manifest.get("requested_cube_depths") != list(DEPTHS):
        failures.append({"check": "fixed sweep settings", "workers": manifest.get("cube_workers"),
                         "depths": manifest.get("requested_cube_depths")})
    expected_pairs = {(depth, name) for depth in DEPTHS for name in expected_targets}
    observed_pairs = [(row.get("requested_cube_depth"), row.get("target", {}).get("name")) for row in rows]
    if len(rows) != 24 or set(observed_pairs) != expected_pairs or len(set(observed_pairs)) != len(observed_pairs):
        failures.append({"check": "depth-target coverage", "rows": len(rows),
                         "missing": sorted([list(pair) for pair in expected_pairs - set(observed_pairs)]),
                         "extra": sorted([list(pair) for pair in set(observed_pairs) - expected_pairs])})

    statuses = {depth: Counter() for depth in DEPTHS}
    times = {depth: [] for depth in DEPTHS}
    verified = Counter()
    sizes: dict[str, dict[int, int]] = {}
    for row in rows:
        target = row["target"]
        name = target["name"]
        depth = row["requested_cube_depth"]
        final = (row.get("synsat") or {}).get("final") or {}
        result = final.get("final", "PROCESS_ERROR")
        statuses[depth][result] += 1
        times[depth].append(float(row["synsat"].get("process_seconds", 0) or 0))
        if target != expected_targets.get(name):
            failures.append({"check": "target definition", "name": name, "depth": depth})
        if row.get("cube_workers") != 16 or row.get("seed") != 1:
            failures.append({"check": "run metadata", "name": name, "depth": depth})
        if result != "SAT":
            continue
        try:
            gates = [[int(op), int(a), int(b)] for op, a, b in final["gates"]]
            output = [int(final["out"][0]), int(final["out"][1])]
            truth = int(target["tt"], 16)
            if len(gates) != int(final["steps"]):
                raise ValueError("gate list length differs from reported size")
            if not baselines.verify(4, truth, 0xFFFF, gates, output):
                raise ValueError("independent AIG/full-truth-table check failed")
            if row.get("witness_independently_verified") is not True:
                raise ValueError("runner's witness check did not pass")
            verified[depth] += 1
            sizes.setdefault(name, {})[depth] = int(final["steps"])
        except Exception as exc:  # compactly retain failures
            failures.append({"check": "SAT witness", "name": name, "depth": depth,
                             "error": f"{type(exc).__name__}: {exc}"})

    size_disagreements = [{"target": name, "gate_counts_by_depth": values}
                          for name, values in sizes.items() if len(set(values.values())) > 1]
    if size_disagreements:
        failures.append({"check": "minimum-size agreement", "disagreements": size_disagreements})
    logs = list((RESULTS / "logs").rglob("*.log"))
    if len(logs) != len(rows):
        failures.append({"check": "solver logs", "observed": len(logs), "expected": len(rows)})

    settings = {}
    for depth in DEPTHS:
        settings[str(depth)] = {
            "statuses": dict(sorted(statuses[depth].items())),
            "solved_targets": sorted(name for name, values in sizes.items() if depth in values),
            "independently_verified_witnesses": verified[depth],
            "aggregate_process_seconds": round(sum(times[depth]), 6),
            "median_process_seconds": round(statistics.median(times[depth]), 6),
        }
    ranking = sorted(DEPTHS,
                     key=lambda depth: (-statuses[depth].get("SAT", 0),
                                        statistics.median(times[depth]), depth))
    audit = {
        "schema": "synsat-hard-npn4-cube-depth-independent-audit/1",
        "target_count": len(expected_targets),
        "worker_count": 16,
        "requested_depths": list(DEPTHS),
        "settings": settings,
        "ranking_rule": "maximize solved targets, then minimize median per-target wall time, then shallower requested depth",
        "ranking_by_rule": ranking,
        "gate_count_disagreements": size_disagreements,
        "solver_log_files": len(logs),
        "failures": failures,
        "valid": not failures and sum(verified.values()) == sum(
            statuses[depth].get("SAT", 0) for depth in DEPTHS),
        "effective_depth_analysis": {
            "source": "synthesis.cpp solve_budget_cubes lowers requested depth until cube count <= kMaxCubes=4096",
            "n4_pair_selectors_per_gate": "C(4+gate,2)",
            "requested_depth_3": ("effective depth 3 only at budgets 3-4; it lowers to depth 2 for budgets 5-9. "
                                  "The tested hard targets have minimum size 9, so budgets 5-9 contain the hard "
                                  "UNSAT/SAT work and use effective depth 2."),
        },
        "scope_note": ("One seed, 60-second cap, and eight hard NPN4 targets. Timings do not establish a "
                       "global cube-depth default."),
    }
    output = RESULTS / "hard-cube-depth-independent-audit.json"
    output.write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"valid": audit["valid"], "failures": len(failures),
                      "witnesses": dict(verified), "ranking": ranking,
                      "output": str(output)}, indent=2))
    return 0 if audit["valid"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

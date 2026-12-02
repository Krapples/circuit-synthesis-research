#!/usr/bin/env python3
"""Independently audit the hard-target SynSat cube-worker sweep."""
from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import statistics
import sys

ROOT = Path(__file__).resolve().parents[2]
SAT = ROOT / "sat-search"
RESULTS = ROOT / "benchmarks" / "results" / "synsat" / "synsat_cube_workers_hard_npn4_20261202"
sys.path.insert(0, str(SAT / "baselines"))
import run_baselines as baselines  # noqa: E402

COUNTS = (0, 1, 2, 4, 6, 8, 11, 16, 22)


def read_jsonl(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip()]


def status(row: dict) -> str:
    return ((row.get("synsat") or {}).get("final") or {}).get("final", "PROCESS_ERROR")


def main() -> int:
    files = ["hard-cube-worker-sweep.jsonl", "hard-cube-worker-extension.jsonl"]
    manifest_paths = ["hard-cube-worker-sweep.manifest.json",
                      "hard-cube-worker-extension.manifest.json"]
    rows = [row for filename in files for row in read_jsonl(RESULTS / filename)]
    manifests = [json.loads((RESULTS / filename).read_text(encoding="utf-8"))
                 for filename in manifest_paths]
    failures: list[dict] = []

    expected_counts = Counter({count: 8 for count in COUNTS})
    observed_counts = Counter(row["cube_workers"] for row in rows)
    if observed_counts != expected_counts:
        failures.append({"check": "count-target coverage", "observed": dict(observed_counts),
                         "expected": dict(expected_counts)})
    pair_counts = Counter((row["cube_workers"], row["target"]["name"]) for row in rows)
    if any(count != 1 for count in pair_counts.values()):
        failures.append({"check": "duplicate setting-target pairs",
                         "duplicates": [list(pair) for pair, count in pair_counts.items() if count != 1]})

    selected = manifests[0].get("targets", [])
    selected_by_name = {target["name"]: target for target in selected}
    if len(selected_by_name) != 8:
        failures.append({"check": "selected target count", "observed": len(selected_by_name)})
    if manifests[0].get("targets") != manifests[1].get("targets"):
        failures.append({"check": "extension target set", "message": "does not match initial sweep"})
    representative_map = {}
    for truth in baselines.npn4_classes():
        support, _, _ = baselines.essential_restrict(4, truth, 0xFFFF)
        if support > 1:
            representative_map[f"npn4-{truth:04x}"] = (truth, support)

    statuses = {count: Counter() for count in COUNTS}
    seconds = {count: [] for count in COUNTS}
    verified = Counter()
    size_by_target: dict[str, dict[int, int]] = {}
    for row in rows:
        name = row["target"]["name"]
        count = row["cube_workers"]
        final = (row.get("synsat") or {}).get("final") or {}
        result_status = final.get("final", "PROCESS_ERROR")
        statuses[count][result_status] += 1
        seconds[count].append(float(row["synsat"].get("process_seconds", 0) or 0))
        target_info = selected_by_name.get(name)
        target_core = ({key: value for key, value in target_info.items()
                        if key != "selection_reason"} if target_info is not None else None)
        if target_core is None or row["target"] != target_core:
            failures.append({"check": "target definition", "name": name})
        representative = representative_map.get(name)
        if representative is None or int(row["target"]["tt"], 16) != representative[0]:
            failures.append({"check": "NPN representative", "name": name})
        if row.get("cube_depth") != 2 or row.get("seed") != 1:
            failures.append({"check": "run settings", "name": name,
                             "cube_workers": count, "depth": row.get("cube_depth"),
                             "seed": row.get("seed")})
        if result_status != "SAT":
            continue
        try:
            gates = [[int(op), int(a), int(b)] for op, a, b in final["gates"]]
            output = [int(final["out"][0]), int(final["out"][1])]
            if len(gates) != int(final["steps"]):
                raise ValueError("reported size does not match gate list")
            if not baselines.verify(4, int(row["target"]["tt"], 16), 0xFFFF, gates, output):
                raise ValueError("independent AIG/full-truth-table verification failed")
            if row.get("witness_independently_verified") is not True:
                raise ValueError("benchmark runner witness check did not pass")
            verified[count] += 1
            size_by_target.setdefault(name, {})[count] = int(final["steps"])
        except Exception as exc:  # retain a bounded failure report
            failures.append({"check": "SAT witness", "name": name, "cube_workers": count,
                             "error": f"{type(exc).__name__}: {exc}"})

    size_disagreements = [
        {"target": name, "gate_counts_by_cube_workers": sizes}
        for name, sizes in size_by_target.items() if len(set(sizes.values())) > 1
    ]
    if size_disagreements:
        failures.append({"check": "minimum-size agreement", "disagreements": size_disagreements})

    logs = list((RESULTS / "logs").rglob("*.log"))
    if len(logs) != len(rows):
        failures.append({"check": "solver logs", "observed": len(logs), "expected": len(rows)})
    for manifest, filename in zip(manifests, manifest_paths):
        if manifest.get("synsat_sha256") != manifests[0].get("synsat_sha256"):
            failures.append({"check": "SynSat binary identity", "manifest": filename})
        payload = [{"name": target["name"], "n": target["n"], "tt": target["tt"]}
                   for target in manifest.get("targets", [])]
        digest = hashlib.sha256(json.dumps(payload, sort_keys=True,
                                           separators=(",", ":")).encode("utf-8")).hexdigest()
        if digest != manifest.get("target_set_sha256"):
            failures.append({"check": "target-set hash", "manifest": filename})

    by_count = {}
    for count in COUNTS:
        by_count[str(count)] = {
            "max_parallel_target_jobs": manifests[0]["concurrency_by_cube_workers"].get(str(count),
                manifests[1]["concurrency_by_cube_workers"].get(str(count))),
            "statuses": dict(sorted(statuses[count].items())),
            "solved_targets": sorted(name for name, sizes in size_by_target.items() if count in sizes),
            "independently_verified_witnesses": verified[count],
            "aggregate_process_seconds": round(sum(seconds[count]), 6),
            "median_process_seconds": round(statistics.median(seconds[count]), 6) if seconds[count] else None,
        }
    ranking = sorted(COUNTS,
                     key=lambda count: (-statuses[count].get("SAT", 0),
                                        statistics.median(seconds[count]) if seconds[count] else float("inf"),
                                        count))
    audit = {
        "schema": "synsat-hard-npn4-cube-worker-independent-audit/1",
        "target_count": len(selected_by_name),
        "targets": [{"name": name, "selection_reason": selected_by_name[name]["selection_reason"]}
                    for name in sorted(selected_by_name)],
        "settings": by_count,
        "ranking_rule": "maximize solved targets, then minimize median per-target wall time, then fewer workers",
        "ranking_by_rule": ranking,
        "joint_gate_count_disagreements": size_disagreements,
        "solver_log_files": len(logs),
        "failures": failures,
        "valid": not failures and sum(verified.values()) == sum(
            statuses[count].get("SAT", 0) for count in COUNTS),
        "scope_note": ("One seed and 60-second cap on eight selected hard NPN4 targets. The sweep bounds "
                       "aggregate parallel cube workers near 22 and supports only the scoped six/16-worker "
                       "schedule; it does not establish a setting for other workloads."),
    }
    output = RESULTS / "hard-cube-worker-independent-audit.json"
    output.write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"valid": audit["valid"], "failures": len(failures),
                      "witnesses": dict(verified), "ranking": ranking,
                      "output": str(output)}, indent=2))
    return 0 if audit["valid"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

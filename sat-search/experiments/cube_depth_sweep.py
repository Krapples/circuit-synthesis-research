#!/usr/bin/env python3
"""Compare cube depths at a fixed 16-worker setting on hard NPN4 targets."""
from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import statistics
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
SAT = ROOT / "sat-search"
BENCHMARKS = ROOT / "benchmarks" / "results" / "synsat"
RESULTS = BENCHMARKS / "synsat_cube_depth_hard_npn4_20261202"
LOGS = RESULTS / "logs"
HARD_MANIFEST = (BENCHMARKS / "synsat_cube_workers_hard_npn4_20261202"
                 / "hard-cube-worker-sweep.manifest.json")
sys.path.insert(0, str(SAT / "experiments"))
import percy_like_benchmark as benchmark  # noqa: E402

WORKER_COUNT = 16
DEPTHS = (1, 2, 3)
SEED = 1
CAP_SECONDS = 60.0


def select_hard_targets() -> tuple[list[dict], dict]:
    hard_manifest = json.loads(HARD_MANIFEST.read_text(encoding="utf-8"))
    selected = [{key: value for key, value in target.items() if key != "selection_reason"}
                for target in hard_manifest["targets"]]
    if len(selected) != 8 or len({target["name"] for target in selected}) != 8:
        raise ValueError("expected the same eight unique hard targets as the worker-count sweep")
    return selected, hard_manifest


def run_one(target: dict, synsat_binary: Path, depth: int, log_path: Path) -> dict:
    argv = ["--n", "4", "--tt", "0x" + target["tt"], "--start", "1", "--max", "12",
            "--seed", str(SEED), *benchmark.COMMON_PROFILE,
            "--cubes", str(WORKER_COUNT), "--cube-depth", str(depth)]
    arm = benchmark.run(synsat_binary, argv, CAP_SECONDS, strict_external_cap=True,
                        log_path=log_path)
    status = ((arm.get("final") or {}).get("final") or "PROCESS_ERROR")
    verified = None
    if status == "SAT":
        verified = benchmark.independently_verify(target, arm["final"], False)
        if not verified:
            raise RuntimeError(f"independent witness check failed: {target['name']} depth={depth}")
    return {"target": target, "cube_workers": WORKER_COUNT,
            "requested_cube_depth": depth, "seed": SEED,
            "synsat": arm, "witness_independently_verified": verified,
            "log": str(log_path.relative_to(ROOT))}


def summarize(rows: list[dict]) -> dict:
    settings = {}
    for depth in DEPTHS:
        selected = [row for row in rows if row["requested_cube_depth"] == depth]
        statuses = Counter(((row.get("synsat") or {}).get("final") or {}).get("final", "PROCESS_ERROR")
                           for row in selected)
        times = [float(row["synsat"].get("process_seconds", 0) or 0) for row in selected]
        settings[str(depth)] = {
            "targets": len(selected),
            "statuses": dict(sorted(statuses.items())),
            "solved_targets": sorted(row["target"]["name"] for row in selected
                                      if ((row.get("synsat") or {}).get("final") or {}).get("final") == "SAT"),
            "aggregate_process_seconds": round(sum(times), 6),
            "median_process_seconds": round(statistics.median(times), 6) if times else None,
            "independently_verified_witnesses": sum(
                row.get("witness_independently_verified") is True for row in selected),
        }
    sizes: dict[str, dict[int, int]] = {}
    for row in rows:
        final = (row.get("synsat") or {}).get("final") or {}
        if final.get("final") == "SAT":
            sizes.setdefault(row["target"]["name"], {})[row["requested_cube_depth"]] = int(final["steps"])
    disagreements = [{"target": name, "gate_counts_by_depth": by_depth}
                     for name, by_depth in sizes.items() if len(set(by_depth.values())) > 1]
    ranking = sorted(DEPTHS,
                     key=lambda depth: (-settings[str(depth)]["statuses"].get("SAT", 0),
                                        settings[str(depth)]["median_process_seconds"], depth))
    return {
        "schema": "synsat-hard-npn4-cube-depth-sweep/1",
        "target_count": len({row["target"]["name"] for row in rows}),
        "worker_count": WORKER_COUNT,
        "cube_depths": list(DEPTHS),
        "settings": settings,
        "ranking_rule": "maximize SAT count, then minimize median per-target wall time, then shallower depth",
        "ranking_by_rule": ranking,
        "gate_count_disagreements_across_solved_depths": disagreements,
        "witness_failures": sum(row.get("witness_independently_verified") is False for row in rows),
        "scope_note": ("Eight hard NPN4 targets; one seed; 60-second cap; 16 cube workers; one target "
                       "process at a time; d=4 omitted because the implementation can lower depth per budget "
                       "when the cube product exceeds 4096."),
    }


def main() -> int:
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--synsat", type=Path, required=True)
    ap.add_argument("--source-commit", required=True)
    ap.add_argument("--build-note", required=True)
    args = ap.parse_args()
    synsat_binary = args.synsat.resolve()
    if not synsat_binary.is_file():
        ap.error(f"SynSat binary not found: {synsat_binary}")

    targets, hard_manifest = select_hard_targets()
    binary_hash = hashlib.sha256(synsat_binary.read_bytes()).hexdigest()
    if binary_hash != hard_manifest.get("synsat_sha256"):
        ap.error("SynSat binary hash does not match the prior hard-target sweep")
    RESULTS.mkdir(parents=True, exist_ok=True)
    output_path = RESULTS / "hard-cube-depth-sweep.jsonl"
    summary_path = RESULTS / "hard-cube-depth-sweep-summary.json"
    manifest_path = RESULTS / "hard-cube-depth-sweep.manifest.json"
    target_digest = hashlib.sha256(json.dumps(
        [{"name": target["name"], "n": target["n"], "tt": target["tt"]} for target in targets],
        sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    manifest = {
        "schema": "synsat-hard-npn4-cube-depth-sweep/1",
        "target_selection_source": str(HARD_MANIFEST.relative_to(ROOT)),
        "targets": targets,
        "target_set_sha256": target_digest,
        "cube_workers": WORKER_COUNT,
        "requested_cube_depths": list(DEPTHS),
        "one_target_process_at_a_time": True,
        "seed": SEED,
        "per_run_outer_cap_seconds": CAP_SECONDS,
        "synsat_common_profile": benchmark.COMMON_PROFILE,
        "synsat_source_commit": args.source_commit,
        "synsat_build_note": args.build_note,
        "synsat_path": str(synsat_binary),
        "synsat_sha256": binary_hash,
        "benchmark_runner_sha256": hashlib.sha256(Path(benchmark.__file__).read_bytes()).hexdigest(),
        "sweep_runner_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "result_file": str(output_path.relative_to(ROOT)),
        "summary_file": str(summary_path.relative_to(ROOT)),
        "log_dir": str(LOGS.relative_to(ROOT)),
        "depth_4_policy": ("not tested: solve_budget_cubes lowers requested depth until the product fits "
                           "kMaxCubes=4096, potentially differently by budget"),
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    rows: list[dict] = []
    with output_path.open("w", encoding="utf-8") as output:
        for depth in DEPTHS:
            depth_dir = LOGS / f"depth-{depth}"
            depth_dir.mkdir(parents=True, exist_ok=True)
            for target in targets:
                start = time.perf_counter()
                row = run_one(target, synsat_binary, depth,
                              depth_dir / f"{target['name']}__seed{SEED}__synsat.log")
                output.write(json.dumps(row, separators=(",", ":")) + "\n")
                output.flush()
                rows.append(row)
                status = ((row.get("synsat") or {}).get("final") or {}).get("final", "PROCESS_ERROR")
                print(json.dumps({"depth": depth, "target": target["name"], "status": status,
                                  "seconds": row["synsat"].get("process_seconds"),
                                  "elapsed": round(time.perf_counter() - start, 3)}), flush=True)
            summary_path.write_text(json.dumps(summarize(rows), indent=2) + "\n", encoding="utf-8")

    result = summarize(rows)
    summary_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"summary": str(summary_path), "ranking": result["ranking_by_rule"],
                      "settings": result["settings"],
                      "size_disagreements": len(result["gate_count_disagreements_across_solved_depths"]),
                      "witness_failures": result["witness_failures"]}, indent=2), flush=True)
    return 0 if not result["gate_count_disagreements_across_solved_depths"] and not result["witness_failures"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

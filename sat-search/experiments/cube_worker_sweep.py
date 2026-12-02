#!/usr/bin/env python3
"""Sweep SynSat cube-worker counts on the hardest NPN4 classes."""
from __future__ import annotations

from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
from pathlib import Path
import statistics
import sys

ROOT = Path(__file__).resolve().parents[2]
SAT = ROOT / "sat-search"
BENCHMARKS = ROOT / "benchmarks" / "results" / "synsat"
RESULTS = BENCHMARKS / "synsat_cube_workers_hard_npn4_20261202"
LOGS = RESULTS / "logs"
sys.path.insert(0, str(SAT / "experiments"))
import percy_like_benchmark as benchmark  # noqa: E402

SOURCE_RESULTS = BENCHMARKS / "synsat_percy_npn4_full_20261201"
WORKER_COUNTS = (0, 1, 2, 4, 6, 8, 11)
SEED = 1
CAP_SECONDS = 60.0
MAX_AGGREGATE_CUBE_WORKERS = 22


def read_jsonl(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip()]


def final_status(row: dict) -> str:
    return ((row.get("synsat") or {}).get("final") or {}).get("final", "PROCESS_ERROR")


def select_hard_targets() -> tuple[list[dict], dict[str, str]]:
    rows = read_jsonl(SOURCE_RESULTS / "all220-auto-cubes.jsonl")
    if len(rows) != 220:
        raise ValueError(f"expected the complete 220-target source run, found {len(rows)}")
    unresolved = [row for row in rows if final_status(row) == "UNKNOWN"]
    solved = [row for row in rows if final_status(row) == "SAT"]
    if len(unresolved) != 4:
        raise ValueError(f"expected four current-default UNKNOWN targets, found {len(unresolved)}")
    slowest_solved = sorted(solved, key=lambda row: row["synsat"].get("process_seconds", 0),
                            reverse=True)[:4]
    selected_rows = unresolved + slowest_solved
    reasons = {row["target"]["name"]: "UNKNOWN at 60-second cap" for row in unresolved}
    reasons.update({row["target"]["name"]: "four slowest SAT targets in the auto-cube run"
                    for row in slowest_solved})
    targets = {target["name"]: target for target in benchmark.load_targets("npn4-full")}
    selected = [targets[name] for name in sorted(reasons)]
    if len(selected) != 8:
        raise ValueError(f"hard target selection did not produce eight unique targets: {len(selected)}")
    return selected, reasons


def run_one(target: dict, synsat_binary: Path, cube_workers: int, log_dir: Path) -> dict:
    argv = ["--n", "4", "--tt", "0x" + target["tt"], "--start", "1", "--max", "12",
            "--seed", str(SEED), *benchmark.COMMON_PROFILE,
            "--cubes", str(cube_workers), "--cube-depth", "2"]
    log_path = log_dir / f"{target['name']}__seed{SEED}__synsat.log"
    arm = benchmark.run(synsat_binary, argv, CAP_SECONDS, strict_external_cap=True,
                        log_path=log_path)
    status = ((arm.get("final") or {}).get("final") or "PROCESS_ERROR")
    verified = None
    if status == "SAT":
        verified = benchmark.independently_verify(target, arm["final"], False)
        if not verified:
            raise RuntimeError(f"independent witness check failed: {target['name']} cubes={cube_workers}")
    return {"target": target, "cube_workers": cube_workers, "cube_depth": 2,
            "seed": SEED, "synsat": arm,
            "witness_independently_verified": verified,
            "log": str(log_path.relative_to(ROOT))}


def summarize(rows: list[dict], worker_counts: tuple[int, ...]) -> dict:
    by_count: dict[str, dict] = {}
    for count in worker_counts:
        selected = [row for row in rows if row["cube_workers"] == count]
        statuses = Counter(final_status(row) for row in selected)
        times = [float(row["synsat"].get("process_seconds", 0) or 0) for row in selected]
        by_count[str(count)] = {
            "targets": len(selected),
            "statuses": dict(sorted(statuses.items())),
            "solved_targets": sorted(row["target"]["name"] for row in selected
                                      if final_status(row) == "SAT"),
            "aggregate_process_seconds": round(sum(times), 6),
            "median_process_seconds": round(statistics.median(times), 6) if times else None,
            "independently_verified_witnesses": sum(
                row["witness_independently_verified"] is True for row in selected),
        }

    size_disagreements = []
    for name in sorted({row["target"]["name"] for row in rows}):
        sizes = {row["cube_workers"]: row["synsat"]["final"].get("steps")
                 for row in rows if row["target"]["name"] == name and final_status(row) == "SAT"}
        if len(set(sizes.values())) > 1:
            size_disagreements.append({"target": name, "gate_counts_by_cube_workers": sizes})

    ranking = sorted(worker_counts,
                     key=lambda count: (-by_count[str(count)]["statuses"].get("SAT", 0),
                                        by_count[str(count)]["aggregate_process_seconds"], count))
    return {
        "schema": "synsat-hard-npn4-cube-worker-sweep/1",
        "target_count": len({row["target"]["name"] for row in rows}),
        "runs_per_setting": len({row["target"]["name"] for row in rows}),
        "cube_worker_counts": list(worker_counts),
        "settings": by_count,
        "ranking_rule": "maximize SAT count, then minimize aggregate process time, then smaller worker count",
        "ranking_by_rule": ranking,
        "size_disagreements_across_solved_settings": size_disagreements,
        "witness_failures": sum(row["witness_independently_verified"] is False for row in rows),
        "scope_note": ("Eight hard NPN4 targets; one seed; 60-second cap; fixed depth 2; approximate "
                       "aggregate worker ceiling 22. Timing ranks are exploratory and one-seed."),
    }


def main() -> int:
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--synsat", type=Path, required=True)
    ap.add_argument("--source-commit", required=True)
    ap.add_argument("--build-note", required=True)
    ap.add_argument("--counts", default=",".join(str(count) for count in WORKER_COUNTS),
                    help="comma-separated --cubes worker counts")
    ap.add_argument("--prefix", default="hard-cube-worker-sweep",
                    help="output filename prefix within the result directory")
    args = ap.parse_args()
    try:
        worker_counts = tuple(int(value) for value in args.counts.split(","))
    except ValueError:
        ap.error("--counts must be comma-separated integers")
    if not worker_counts or len(set(worker_counts)) != len(worker_counts) or any(
            count < 0 or count > MAX_AGGREGATE_CUBE_WORKERS for count in worker_counts):
        ap.error(f"--counts must be unique integers from 0 to {MAX_AGGREGATE_CUBE_WORKERS}")
    synsat_binary = args.synsat.resolve()
    if not synsat_binary.is_file():
        ap.error(f"SynSat binary not found: {synsat_binary}")

    selected, reasons = select_hard_targets()
    RESULTS.mkdir(parents=True, exist_ok=True)
    output_path = RESULTS / f"{args.prefix}.jsonl"
    summary_path = RESULTS / f"{args.prefix}-summary.json"
    manifest_path = RESULTS / f"{args.prefix}.manifest.json"
    target_digest = hashlib.sha256(json.dumps(
        [{"name": t["name"], "n": t["n"], "tt": t["tt"]} for t in selected],
        sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    controls = {}
    for count, prefix in ((0, "all220"), (6, "all220-auto-cubes")):
        source_rows = {row["target"]["name"]: row
                       for row in read_jsonl(SOURCE_RESULTS / f"{prefix}.jsonl")}
        controls[str(count)] = {
            name: {"status": final_status(source_rows[name]),
                   "process_seconds": source_rows[name]["synsat"].get("process_seconds"),
                   "final": source_rows[name]["synsat"].get("final")}
            for name in reasons
        }
    concurrency_by_count = {
        str(count): min(len(selected), max(1, MAX_AGGREGATE_CUBE_WORKERS // max(count, 1)))
        for count in worker_counts
    }
    manifest = {
        "schema": "synsat-hard-npn4-cube-worker-sweep/1",
        "target_selection": "four UNKNOWN at the current-default 60-second cap plus the four slowest SAT targets from that run",
        "targets": [{**target, "selection_reason": reasons[target["name"]]} for target in selected],
        "target_set_sha256": target_digest,
        "cube_worker_counts": list(worker_counts),
        "cube_depth": 2,
        "aggregate_cube_worker_ceiling": MAX_AGGREGATE_CUBE_WORKERS,
        "concurrency_by_cube_workers": concurrency_by_count,
        "controls_from_previous_full_runs": controls,
        "seed": SEED,
        "per_run_outer_cap_seconds": CAP_SECONDS,
        "synsat_common_profile": benchmark.COMMON_PROFILE,
        "synsat_source_commit": args.source_commit,
        "synsat_build_note": args.build_note,
        "synsat_path": str(synsat_binary),
        "synsat_sha256": hashlib.sha256(synsat_binary.read_bytes()).hexdigest(),
        "benchmark_runner_sha256": hashlib.sha256(
            Path(benchmark.__file__).read_bytes()).hexdigest(),
        "sweep_runner_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "result_file": str(output_path.relative_to(ROOT)),
        "summary_file": str(summary_path.relative_to(ROOT)),
        "log_dir": str(LOGS.relative_to(ROOT)),
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    rows: list[dict] = []
    with output_path.open("w", encoding="utf-8") as output:
        for cube_workers in worker_counts:
            count_dir = LOGS / f"cubes-{cube_workers}"
            count_dir.mkdir(parents=True, exist_ok=True)
            max_parallel = manifest["concurrency_by_cube_workers"][str(cube_workers)]
            completed = 0
            with ThreadPoolExecutor(max_workers=max_parallel) as pool:
                future_to_target = {
                    pool.submit(run_one, target, synsat_binary, cube_workers, count_dir): target
                    for target in selected
                }
                for future in as_completed(future_to_target):
                    row = future.result()
                    output.write(json.dumps(row, separators=(",", ":")) + "\n")
                    output.flush()
                    rows.append(row)
                    completed += 1
                    status = ((row.get("synsat", {}).get("final") or {}).get("final")
                              or "PROCESS_ERROR")
                    print(json.dumps({"cube_workers": cube_workers, "done": completed,
                                      "total": len(selected), "target": row["target"]["name"],
                                      "status": status,
                                      "seconds": row["synsat"].get("process_seconds")}))
            current = summarize(rows, worker_counts)
            summary_path.write_text(json.dumps(current, indent=2) + "\n", encoding="utf-8")

    result = summarize(rows, worker_counts)
    summary_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"summary": str(summary_path),
                      "ranking_by_rule": result["ranking_by_rule"],
                      "settings": {count: {"statuses": item["statuses"],
                                           "aggregate_process_seconds": item["aggregate_process_seconds"]}
                                  for count, item in result["settings"].items()},
                      "size_disagreements": len(result["size_disagreements_across_solved_settings"]),
                      "witness_failures": result["witness_failures"]}, indent=2))
    return 0 if not result["size_disagreements_across_solved_settings"] and not result["witness_failures"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

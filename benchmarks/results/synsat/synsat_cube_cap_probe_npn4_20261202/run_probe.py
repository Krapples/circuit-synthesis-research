#!/usr/bin/env python3
"""Run the bounded, no-proof NPN4 depth-3 cube-cap probe serially."""
from __future__ import annotations

from collections import Counter
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import sys

ROOT = Path(__file__).resolve().parents[3]
SAT = ROOT / "sat-search"
HERE = Path(__file__).resolve().parent
TARGET_NAMES = {
    "npn4-1668", "npn4-1669", "npn4-166a", "npn4-166b",
    "npn4-166e", "npn4-1681", "npn4-1683", "npn4-16ad",
}
SEED = 1
CAP_SECONDS = 60.0
CUBE_WORKERS = 16
CUBE_DEPTH = 3
EXPECTED_PROBE_BINARY_SHA256 = "21245a4d248cac4aa394be7705949aa5fcd3ef5ed8d1508028de264ff844c667"
EXPECTED_TEMPORARY_SOURCE_SHA256 = "e9a5724a5a1f31e51002c18b8b02a6e6abfa6e608ecdb1996549524bf051b38b"

sys.path.insert(0, str(SAT / "experiments"))
import percy_like_benchmark as bench  # noqa: E402


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Replay the historical depth-3 cap probe against its source-pinned build.")
    parser.add_argument(
        "--historical-worktree", type=Path, required=True,
        help="worktree at source commit ad113d3 with the recorded temporary cap patch and probe binary")
    parser.add_argument(
        "--output-dir", type=Path, required=True,
        help="new output directory; must not replace the preserved historical result packet")
    args = parser.parse_args()
    historical_root = args.historical_worktree.resolve()
    output_dir = args.output_dir.resolve()
    synthesis_cpp = historical_root / "sat-search" / "native" / "experimental_cdcl" / "synthesis.cpp"
    synthesis_binary = (historical_root / "sat-search" / "native" / "experimental_cdcl" / "build"
                        / "Release" / "synsat_synth_cli_cube_cap_probe.exe")
    log_dir = output_dir / "logs"
    output = output_dir / "cube-cap-probe.jsonl"
    summary_path = output_dir / "cube-cap-probe-summary.json"
    manifest_path = output_dir / "cube-cap-probe.manifest.json"

    if output_dir == HERE:
        raise RuntimeError("replay output must be outside the preserved historical result directory")

    if not synthesis_cpp.is_file():
        raise RuntimeError(
            f"historical source not found at {synthesis_cpp}; use a separate worktree at ad113d3")
    if not synthesis_binary.is_file() or sha256(synthesis_binary) != EXPECTED_PROBE_BINARY_SHA256:
        raise RuntimeError("probe binary is missing or does not match the recorded SHA-256")
    if sha256(synthesis_cpp) != EXPECTED_TEMPORARY_SOURCE_SHA256:
        raise RuntimeError(
            "reapply the recorded temporary cube-cap patch and rebuild before replaying; "
            "the normal source has been restored"
        )

    targets = [target for target in bench.load_targets("npn4-full")
               if target["name"] in TARGET_NAMES]
    if {target["name"] for target in targets} != TARGET_NAMES:
        raise RuntimeError("hard NPN4 target selection did not resolve exactly")

    target_payload = [{"name": t["name"], "n": t["n"], "tt": t["tt"]} for t in targets]
    target_digest = hashlib.sha256(json.dumps(
        target_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    manifest = {
        "schema": "synsat-cube-cap-probe/1",
        "question": "Does true depth 3 at budgets 8 and 9 help on the selected hard NPN4 targets?",
        "target_count": len(targets),
        "targets": targets,
        "target_set_sha256": target_digest,
        "source_commit_before_temporary_probe_patch": "ad113d3",
        "temporary_patch": {
            "file": "sat-search/native/experimental_cdcl/synthesis.cpp",
            "rule": "Use a 200000 cube cap only when n==4, budget is 8 or 9, and proof output/LRUP are both off; use kMaxCubes=4096 otherwise.",
            "requested_cube_depth": CUBE_DEPTH,
            "effective_depth_at_budgets_8_9": 3,
            "cube_counts": {"8": 89100, "9": 163350},
        },
        "cube_workers": CUBE_WORKERS,
        "seed": SEED,
        "per_run_outer_cap_seconds": CAP_SECONDS,
        "target_processes_in_flight": 1,
        "proof_output": False,
        "synsat_profile": bench.CURRENT_DEFAULT_PROFILE,
        "basis": "free-NOT binary AND/OR AIG; two-input AND-type gates",
        "semantics": "complete functions; minimum gate count by increasing exact-budget search",
        "binary_path": str(synthesis_binary),
        "binary_sha256": sha256(synthesis_binary),
        "temporary_synthesis_cpp_path": str(synthesis_cpp),
        "temporary_synthesis_cpp_sha256": sha256(synthesis_cpp),
        "runner_sha256": sha256(Path(__file__).resolve()),
        "benchmark_helper_sha256": sha256(SAT / "experiments" / "percy_like_benchmark.py"),
        "log_dir": str(log_dir),
        "output_directory": str(output_dir),
        "witness_validation": "bench.independently_verify re-simulates each returned circuit over all 2^4 rows",
    }
    output_dir.mkdir(parents=True, exist_ok=False)
    log_dir.mkdir(parents=True, exist_ok=True)
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    rows = []
    with output.open("w", encoding="utf-8") as stream:
        for target in targets:
            args = [
                "--n", "4", "--tt", "0x" + target["tt"],
                "--start", "1", "--max", "12", "--seed", str(SEED),
                *bench.CURRENT_DEFAULT_PROFILE,
                "--cubes", str(CUBE_WORKERS),
                "--cube-depth", str(CUBE_DEPTH),
            ]
            log_path = log_dir / f"{target['name']}__seed{SEED}__depth3-cap200k.log"
            result = bench.run(synthesis_binary, args, CAP_SECONDS,
                               strict_external_cap=True, log_path=log_path)
            result["witness_independently_verified"] = bench.independently_verify(
                target, result["final"], False)
            if result["final"] and result["final"].get("final") == "SAT":
                if result["witness_independently_verified"] is not True:
                    raise RuntimeError(f"independent witness check failed: {target['name']}")
            row = {
                "target": target,
                "seed": SEED,
                "cube_workers": CUBE_WORKERS,
                "requested_cube_depth": CUBE_DEPTH,
                "variant": "depth3-cap200000-at-budgets8-9-proof-free",
                "synsat": result,
            }
            rows.append(row)
            stream.write(json.dumps(row, sort_keys=True) + "\n")
            stream.flush()
            print(json.dumps({
                "done": len(rows), "total": len(targets),
                "target": target["name"],
                "final": (result.get("final") or {}).get("final"),
                "process_seconds": result.get("process_seconds"),
                "witness_independently_verified": result.get("witness_independently_verified"),
            }), flush=True)

    statuses = Counter((row["synsat"].get("final") or {}).get("final", "PROCESS_ERROR")
                       for row in rows)
    times = [float(row["synsat"].get("process_seconds", 0) or 0) for row in rows]
    summary = {
        "schema": "synsat-cube-cap-probe-summary/1",
        "target_count": len(rows),
        "statuses": dict(sorted(statuses.items())),
        "solved_targets": [row["target"]["name"] for row in rows
                           if (row["synsat"].get("final") or {}).get("final") == "SAT"],
        "independently_verified_witnesses": sum(
            row["synsat"].get("witness_independently_verified") is True for row in rows),
        "witness_failures": sum(
            (row["synsat"].get("final") or {}).get("final") == "SAT"
            and row["synsat"].get("witness_independently_verified") is not True
            for row in rows),
        "aggregate_process_seconds": round(sum(times), 6),
        "median_process_seconds": round(statistics.median(times), 6) if times else None,
        "scope_note": "One seed, 60-second cap, 8 selected hard NPN4 targets; proof-free bounded depth-3 probe.",
    }
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()

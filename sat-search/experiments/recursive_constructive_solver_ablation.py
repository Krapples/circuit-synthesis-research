#!/usr/bin/env python3
"""Matched recursive-constructive solver-option pilot.

Runs a frozen C0 profile, C0 + blocking literals, and C0 + TieredLbd on
predeclared exact-budget and minimum-search jobs. SAT witnesses are independently
simulated against the complete target table. UNSAT remains a solver verdict.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import subprocess
import tempfile
import threading
import time
from pathlib import Path

import psutil

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / "sat-search" / "results" / "recursive_constructive_solver_ablation_20261201"
SOURCE = ROOT / "sat-search" / "results" / "synsat_percy_frontend_parity_20261201" / "paired-n5n8-recursive-constructive-tablefile-cap30.jsonl"
PROFILE = [
    "--cegar-order", "first", "--initial-rows", "1", "--cegar-refine", "single",
    "--cardinality", "sequential", "--operator-order", "percy", "--truth-table-ops",
    "--colex-fanins", "--no-basic-noreapply", "--symvar", "--dynamic-simulation-vars",
    "--cubes", "0", "--recursive-constructive",
]
ARMS = {
    "C0": [],
    "blocking-literals": ["--blocking-literals"],
    "tiered-lbd": ["--reduce", "tiered-lbd", "--reduce-increment", "300"],
}
TARGETS = [
    ("graph-02", 8), ("graph-03", 7),
    ("generated-10", 7), ("generated-09", 7),
    ("comparator-07", 8), ("comparator-09", 7),
    ("random-monotone-08", 9), ("random-monotone-04", 7),
]
EXCLUDED = ["hypergraph-14", "comparator-10", "read-once-02"]
PILOT_HOLDOUTS = ["comparator-04", "random-monotone-10"]
CAP_SECONDS = 30.0
PROCESS_LOCK = threading.Lock()
ACTIVE_PROCESSES = 0
PEAK_ACTIVE_PROCESSES = 0


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def targets_from_source() -> dict[str, dict]:
    out = {}
    for line in SOURCE.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        target = row["target"]
        if target["name"] in {name for name, _ in TARGETS}:
            out[target["name"]] = target
    missing = {name for name, _ in TARGETS} - out.keys()
    if missing:
        raise RuntimeError(f"predeclared targets missing from source: {sorted(missing)}")
    return out


def verify_witness(target: dict, final: dict | None, exact_budget: int | None = None) -> bool | None:
    if not final or final.get("final") != "SAT":
        return None
    gates, output = final.get("gates"), final.get("out")
    if gates is None or output is None:
        return False
    n, truth = target["n"], int(target["tt"], 16)
    if final.get("steps", len(gates)) != len(gates):
        return False
    if exact_budget is not None and len(gates) != exact_budget:
        return False
    if len(output) != 2:
        return False
    if int(output[1]) not in (0, 1):
        return False
    # all_steps_used is an encoding invariant; also check it directly on each
    # returned certificate so every counted gate contributes to the output.
    reachable = set()
    stack = [int(output[0])]
    while stack:
        wire = stack.pop()
        if wire < n:
            continue
        gate_index = wire - n
        if gate_index < 0 or gate_index >= len(gates):
            return False
        if gate_index in reachable:
            continue
        reachable.add(gate_index)
        _, a, b = gates[gate_index]
        if int(a) < 0 or int(b) < 0 or int(a) >= wire or int(b) >= wire:
            return False
        stack.extend((int(a), int(b)))
    if len(reachable) != len(gates):
        return False
    for row in range(1 << n):
        values = [(row >> i) & 1 for i in range(n)]
        for op, a, b in gates:
            if int(a) < 0 or int(b) < 0 or int(a) >= len(values) or int(b) >= len(values):
                return False
            if int(op) < 0 or int(op) > 15:
                return False
            index = values[a] | (values[b] << 1)
            values.append((int(op) >> index) & 1)
        wire, phase = int(output[0]), int(output[1])
        if wire < 0 or wire >= len(values) or (values[wire] ^ phase) != ((truth >> row) & 1):
            return False
    return True


def collect_process(cmd: list[str], cap: float) -> dict:
    global ACTIVE_PROCESSES, PEAK_ACTIVE_PROCESSES
    started = time.perf_counter()
    peak_rss = 0
    with tempfile.TemporaryFile(mode="w+b") as stdout_file, tempfile.TemporaryFile(mode="w+b") as stderr_file:
        proc = subprocess.Popen(cmd, stdout=stdout_file, stderr=stderr_file)
        with PROCESS_LOCK:
            ACTIVE_PROCESSES += 1
            PEAK_ACTIVE_PROCESSES = max(PEAK_ACTIVE_PROCESSES, ACTIVE_PROCESSES)
        process = psutil.Process(proc.pid)
        timed_out = False
        while proc.poll() is None:
            try:
                rss = process.memory_info().rss
                for child in process.children(recursive=True):
                    try:
                        rss += child.memory_info().rss
                    except psutil.Error:
                        pass
                peak_rss = max(peak_rss, rss)
            except psutil.Error:
                pass
            if time.perf_counter() - started >= cap:
                timed_out = True
                try:
                    process.kill()
                except psutil.Error:
                    proc.kill()
                break
            time.sleep(0.04)
        try:
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
        with PROCESS_LOCK:
            ACTIVE_PROCESSES -= 1
        stdout_file.seek(0)
        stdout = stdout_file.read().decode("utf-8", "replace")
        stderr_file.seek(0)
        stderr = stderr_file.read().decode("utf-8", "replace")
    budgets, final, auxiliary = [], None, []
    for line in stdout.splitlines():
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if "k" in value:
            budgets.append(value)
        if "final" in value:
            final = value
        if any(key in value for key in ("constructive_attempts", "constructive_result", "shortcut")):
            auxiliary.append(value)
    if final is None and timed_out:
        final = {"final": "UNKNOWN", "reason": "external_timeout"}
    return {"process_seconds": time.perf_counter() - started,
            "return_code": proc.returncode, "external_timeout": timed_out,
            "sampled_peak_rss_bytes": peak_rss, "budgets": budgets, "final": final,
            "auxiliary": auxiliary, "stderr_tail": stderr[-1500:]}


def make_command(exe: Path, target: dict, budget: int | None, seed: int) -> tuple[list[str], tempfile.TemporaryDirectory | None]:
    n = target["n"]
    maximum = {5: 16, 6: 24, 7: 32, 8: 40}[n]
    start, stop = (1, maximum) if budget is None else (budget, budget)
    common = ["--n", str(n), "--start", str(start), "--max", str(stop), "--seed", str(seed), *PROFILE]
    if n <= 6:
        return [str(exe), "--tt", "0x" + target["tt"], *common], None
    td = tempfile.TemporaryDirectory(prefix="synsat-ablation-")
    table_path = Path(td.name) / "truth.table"
    truth = int(target["tt"], 16)
    table_path.write_text("".join(f"{r} {(truth >> r) & 1}\n" for r in range(1 << n)), encoding="ascii")
    return [str(exe), "--table-file", str(table_path), *common], td


def build_jobs(targets: dict[str, dict], seeds: list[int], modes: list[str]) -> list[dict]:
    jobs = []
    for seed in seeds:
        for mode in modes:
            for i, (name, budget) in enumerate(TARGETS):
                arm_order = list(ARMS)
                shift = (i + seed + (0 if mode == "fixed" else 1)) % len(arm_order)
                arm_order = arm_order[shift:] + arm_order[:shift]
                jobs.append({"target": targets[name], "diagnostic_budget": budget,
                             "seed": seed, "mode": mode, "arm_order": arm_order})
    return jobs


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--synsat", type=Path, default=ROOT / "sat-search/native/experimental_cdcl/build/Release/synsat_synth_cli.exe")
    ap.add_argument("--cap", type=float, default=CAP_SECONDS)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--seeds", default="1,2")
    ap.add_argument("--stage", choices=("all", "fixed", "full"), default="all")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    if not 1 <= args.workers <= 8:
        ap.error("workers must be between 1 and 8; initial pilot cap is four")
    if not args.synsat.is_file():
        ap.error(f"SynSat executable not found: {args.synsat}")
    seeds = [int(x) for x in args.seeds.split(",")]
    if not seeds or len(set(seeds)) != len(seeds):
        ap.error("seeds must be a nonempty comma-separated set")
    modes = ["fixed", "full"] if args.stage == "all" else [args.stage]
    targets = targets_from_source()
    output = args.output or RESULTS / f"paired-serial-arms-recursive-constructive-{args.stage}-seeds{'-'.join(map(str,seeds))}.jsonl"
    output.parent.mkdir(parents=True, exist_ok=True)
    memory = psutil.virtual_memory()
    manifest = {
        "schema": "recursive-constructive-option-ablation/1",
        "hypothesis": "On the recursive-constructive Percy-like profile, blocking literals and TieredLbd may improve per-budget search and/or full minimum search; evaluate separately.",
        "circuit_model": "complete single-output truth table; AIG AND/OR/NOT truth-table operators as encoded by SynSat; all_steps_used=true",
        "arms": {name: PROFILE + flags for name, flags in ARMS.items()},
        "targets": [{"target": targets[name], "diagnostic_budget": k} for name, k in TARGETS],
        "seeds": seeds, "stages": modes, "per_process_hard_cap_seconds": args.cap,
        "workers": args.workers, "synsat_path": str(args.synsat.resolve()),
        "synsat_sha256": sha256(args.synsat), "host_logical_cpus": psutil.cpu_count(),
        "ram_available_at_launch_bytes": memory.available, "ram_total_bytes": memory.total,
        "required_memory_headroom_fraction": 0.20,
        "estimated_memory_limit_bytes": int(memory.available * 0.8),
        "cpu_placement": "one process per active target-seed-mode block; its three arms run serially; --cubes 0; no nested solver workers",
        "predictive_stop": "disabled; no --time-limit argument; outer hard timeout only",
        "fixed_semantics": "--start k --max k singleton budget; a SAT witness proves feasibility at exactly k used steps; UNSAT at k proves nothing about smaller sizes",
        "unsat_grade": "solver verdict only; no proof checker attached",
        "witness_check": "re-simulate returned circuit over every complete truth-table row and verify gate count",
        "excluded_targets": EXCLUDED, "pilot_holdouts": PILOT_HOLDOUTS,
        "promotion_holdout_registry": "No predeclared 24-target promotion holdout registry found; this pilot makes no promotion claim.",
        "source_manifest": str(SOURCE.with_suffix(".manifest.json")),
        "source_sha256": sha256(SOURCE), "output": str(output.resolve()),
    }
    manifest_path = output.with_suffix(".manifest.json")
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    jobs = build_jobs(targets, seeds, modes)
    def run_job(job: dict) -> list[dict]:
        target = job["target"]
        budget = job["diagnostic_budget"] if job["mode"] == "fixed" else None
        rows = []
        for arm in job["arm_order"]:
            job_started = time.perf_counter()
            argv, td = make_command(args.synsat.resolve(), target, budget, job["seed"])
            try:
                result = collect_process([*argv, *ARMS[arm]], args.cap)
            finally:
                if td is not None:
                    td.cleanup()
            result["wall_seconds_including_input_setup"] = time.perf_counter() - job_started
            final = result["final"]
            valid_final = final is not None and final.get("final") in {
                "SAT", "UNSAT_WITHIN_RANGE", "UNKNOWN"
            }
            if not result["external_timeout"] and (
                result["return_code"] not in (0, 1) or not valid_final
            ):
                raise RuntimeError(f"solver process/parse failure: exit={result['return_code']} final={final!r}; {result['stderr_tail']}")
            query_budget = None
            if budget is not None:
                query_budget = next((record for record in result["budgets"]
                                     if record.get("k") == budget), None)
            result["budget_query_recorded"] = query_budget is not None
            result["diagnostic_classification"] = "not-applicable"
            if budget is not None:
                if final and final.get("final") == "SAT":
                    result["diagnostic_classification"] = (
                        "exact-k-sat" if final.get("steps") == budget and query_budget
                        and query_budget.get("status") == "SAT" else "shortcut-or-unconfirmed-sat"
                    )
                elif final and final.get("final") == "UNSAT_WITHIN_RANGE":
                    if not query_budget or query_budget.get("status") != "UNSAT":
                        raise RuntimeError(f"UNSAT at budget {budget} lacks a matching budget summary")
                    result["diagnostic_classification"] = "solver-unsat-at-k"
                elif result["external_timeout"]:
                    result["diagnostic_classification"] = "timeout-open"
                else:
                    result["diagnostic_classification"] = "unknown-open"
            check = verify_witness(target, final, budget if budget is not None and final and
                                   final.get("final") == "SAT" and final.get("steps") == budget else None)
            if check is False:
                raise RuntimeError(f"independent witness verification failed for {target['name']} {arm} {job['mode']}")
            result["witness_independently_verified"] = check
            rows.append({"target": target, "target_name": target["name"],
                         "diagnostic_budget": budget, "seed": job["seed"],
                         "mode": job["mode"], "arm": arm, "arm_order": job["arm_order"],
                         "result": result})
        return rows

    with output.open("w", encoding="utf-8") as stream:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = {}
            for job in jobs:
                futures[pool.submit(run_job, job)] = job
            done_blocks = 0
            for future in concurrent.futures.as_completed(futures):
                try:
                    rows = future.result()
                except Exception as exc:
                    job = futures[future]
                    rows = [{"target_name": job["target"]["name"], "mode": job["mode"],
                             "seed": job["seed"], "arm": arm,
                             "error": f"{type(exc).__name__}: {exc}"}
                            for arm in job["arm_order"]]
                for row in rows:
                    stream.write(json.dumps(row, sort_keys=True) + "\n")
                    result = row.get("result", {})
                    print(json.dumps({"target": row["target_name"], "mode": row["mode"],
                                      "arm": row["arm"], "arm_order": row.get("arm_order"),
                                      "seed": row["seed"], "final": result.get("final"),
                                      "wall_seconds": result.get("wall_seconds_including_input_setup"),
                                      "sampled_peak_rss_bytes": result.get("sampled_peak_rss_bytes"),
                                      "error": row.get("error")}), flush=True)
                stream.flush()
                done_blocks += 1
                print(json.dumps({"paired_blocks_done": done_blocks, "paired_blocks_total": len(jobs)}), flush=True)
    manifest["actual_max_concurrency_observed"] = PEAK_ACTIVE_PROCESSES
    manifest["timing_schedule"] = "all three arms serial within each target/seed/mode block; blocks parallelized up to workers; arm order rotated by target, seed, and mode"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()

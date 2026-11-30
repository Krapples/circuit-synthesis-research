"""Hard-wall screen for alternate PySAT backends on L-meta-1343 case b:1-1-4.

Each backend runs in its own subprocess. A worker-local timer asks the solver to interrupt;
the parent also terminates a worker that remains active past the wall cap and short grace.
This makes the probe safe for CaDiCaL backends that may ignore PySAT interruption.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SAT_SEARCH = ROOT / "sat-search"
sys.path.insert(0, str(HERE))

import l1343_case_b_solver_probe as probe


def hashes():
    names = (
        "experiments/l1343_case_b_solver_probe.py",
        "experiments/l1343_case_b_other_solvers.py",
        "l1343_full.py",
        "cube_search.py",
        "rulesets.py",
    )
    return {name: hashlib.sha256((SAT_SEARCH / name).read_bytes()).hexdigest() for name in names}


def worker_main(solver, conflicts, wall_cap, telemetry, worker_status, worker_result, extra_fixgates=()):
    worker_status.write_text(json.dumps({"event": "worker_ready", "at": time.time()}), encoding="utf-8")
    result = probe.run_one(solver, conflicts, wall_cap, telemetry, extra_fixgates)
    worker_result.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"solver": solver, "status": result["status"], "wall_seconds": result["wall_seconds"]}),
          flush=True)


def run_worker(solver, conflicts, wall_cap, grace, outdir, stem, extra_fixgates=()):
    telemetry = outdir / f"{stem}_{solver}_telemetry.jsonl"
    worker_status = outdir / f".{stem}_{solver}_worker_status.json"
    worker_result = outdir / f".{stem}_{solver}_worker_result.json"
    for path in (telemetry, worker_status, worker_result):
        path.unlink(missing_ok=True)

    command = [sys.executable, "-B", str(Path(__file__).resolve()), "--worker", solver,
               "--conflicts", str(conflicts), "--wall-cap", str(wall_cap),
               "--telemetry", str(telemetry), "--worker-status", str(worker_status),
               "--worker-result", str(worker_result)]
    for gate in extra_fixgates:
        command.extend(("--extra-fixgate", *(str(value) for value in gate)))
    launched = time.perf_counter()
    process = subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               text=True, env=os.environ.copy())
    deadline = None
    timed_out = False
    while process.poll() is None:
        now = time.perf_counter()
        if worker_status.exists() and deadline is None:
            deadline = now + wall_cap + grace
        if deadline is not None and now >= deadline:
            timed_out = True
            process.terminate()
            try:
                process.wait(timeout=1.0)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait(timeout=1.0)
            break
        if deadline is None and now - launched > 30.0:
            timed_out = True
            process.terminate()
            process.wait(timeout=1.0)
            break
        time.sleep(0.02)

    stdout, stderr = process.communicate()
    elapsed = time.perf_counter() - launched
    if not timed_out and process.returncode == 0 and worker_result.exists():
        result = json.loads(worker_result.read_text(encoding="utf-8"))
        result["external_wall_seconds"] = round(elapsed, 4)
        result["external_termination"] = "worker_returned"
    elif timed_out:
        events = []
        if telemetry.exists():
            events = [json.loads(line) for line in telemetry.read_text(encoding="utf-8").splitlines() if line]
        start = next((event for event in events if event.get("event") == "solver_call_start"), None)
        result = {
            "solver": solver,
            "conflicts_per_solve_call": conflicts,
            "wall_cap_seconds": wall_cap,
            "external_grace_seconds": grace,
            "status": "KILLED_AT_WALL_CAP" if start else "KILLED_BEFORE_SOLVE_CALL",
            "raw_solver_status": "unknown",
            "wall_seconds": round(elapsed, 4),
            "run_cube_seconds": None,
            "solve_calls": 1 if start else 0,
            "direct_interrupt": "requested by worker timer; process did not return before parent deadline",
            "stats": None,
            "solver_call_start": start,
            "full_function_witness_check": None,
            "circuit": None,
            "telemetry": str(telemetry),
            "worker_exit_code": process.returncode,
            "stdout": stdout[-1000:],
            "stderr": stderr[-1000:],
        }
    else:
        result = {
            "solver": solver,
            "status": "WORKER_ERROR",
            "raw_solver_status": "error",
            "wall_seconds": round(elapsed, 4),
            "worker_exit_code": process.returncode,
            "stdout": stdout[-1000:],
            "stderr": stderr[-1000:],
            "telemetry": str(telemetry),
        }
    worker_status.unlink(missing_ok=True)
    worker_result.unlink(missing_ok=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--solvers", nargs="+", choices=("cadical195", "glucose42", "maplechrono", "maplecm"),
                        default=("cadical195", "glucose42"))
    parser.add_argument("--conflicts", type=int, default=100_000)
    parser.add_argument("--wall-cap", type=float, default=15.0)
    parser.add_argument("--external-grace", type=float, default=0.5)
    parser.add_argument("--worker", choices=("cadical195", "glucose42", "maplechrono", "maplecm"))
    parser.add_argument("--extra-fixgate", nargs=4, action="append", type=int, default=[],
                        metavar=("OFFSET", "OP", "LEFT", "RIGHT"))
    parser.add_argument("--telemetry", type=Path)
    parser.add_argument("--worker-status", type=Path)
    parser.add_argument("--worker-result", type=Path)
    args = parser.parse_args()

    if args.worker:
        required = (args.telemetry, args.worker_status, args.worker_result)
        if any(path is None for path in required):
            parser.error("worker mode requires telemetry and worker status/result paths")
        worker_main(args.worker, args.conflicts, args.wall_cap, args.telemetry,
                    args.worker_status, args.worker_result, args.extra_fixgate)
        return

    if args.output is None:
        parser.error("--output is required")
    if args.conflicts < 1 or args.wall_cap <= 0 or args.external_grace < 0:
        parser.error("conflict, wall, and grace settings must be nonnegative (conflicts/wall positive)")
    if args.extra_fixgate:
        expected = list(range(3, 3 + len(args.extra_fixgate)))
        if [gate[0] for gate in args.extra_fixgate] != expected:
            parser.error(f"extra fixgate offsets must continue the case-B prefix as {expected}")
        for offset, op, left, right in args.extra_fixgate:
            if op not in (0, 1) or not 0 <= left < right < probe.shard.n + offset:
                parser.error(f"invalid monotone binary fixgate: {(offset, op, left, right)}")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    if args.output.exists():
        parser.error(f"output already exists: {args.output}")

    task = probe.case_args("maplechrono")
    record = {
        "schema": "l1343-case-b-alternative-solvers/1",
        "decision": "Screen CaDiCaL and Glucose on the exact case-B cube not directly tried in prior records.",
        "scope": {
            "problem": "L-meta-1343 shard 2, size-19 case B",
            "piece": "b:1-1-4",
            "input_count": probe.shard.n,
            "edges": [list(edge) for edge in probe.shard.EDGES],
            "exact_gate_budget": task[2],
            "basis": "monotone fan-in-two AND/OR",
            "pinned_prefix": [[1, 6, 9], [1, 7, 10], [1, 1, 4],
                              *[list(gate[1:]) for gate in args.extra_fixgate]],
            "extra_fixgates_with_offsets": args.extra_fixgate,
            "active_fast_rules": sorted(key for key, value in task[7].items()
                                         if key not in ("fixgates", "colex_from", "portcosts")
                                         and value is not False and value is not None),
        },
        "settings": {
            "conflicts_per_solve_call": args.conflicts,
            "worker_wall_cap_seconds": args.wall_cap,
            "external_grace_seconds": args.external_grace,
            "parallel_solver_jobs": 1,
            "process_isolation": True,
        },
        "sources": hashes(),
        "results": [],
        "interpretation": "A wall timeout or worker kill is unknown. A witness is checked over all 2^11 inputs; UNSAT covers only this cube.",
    }
    for solver in args.solvers:
        result = run_worker(solver, args.conflicts, args.wall_cap, args.external_grace,
                            args.output.parent, args.output.stem, args.extra_fixgate)
        record["results"].append(result)
        args.output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"solver": solver, "status": result["status"],
                          "wall_seconds": result["wall_seconds"],
                          "stats": result.get("stats"), "telemetry": result.get("telemetry")}), flush=True)


if __name__ == "__main__":
    main()

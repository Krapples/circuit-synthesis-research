"""Bounded solver screen for the untouched L-meta-1343 size-19 case-B survivor b:1-1-4.

Runs the same exact pinned monotone instance sequentially with MapleChrono and MapleCM (unless
overridden), using the production shard-2 --fast rules, a per-solve conflict cap, and a whole-run
wall cap. This is a diagnostic screen, not an exclusion proof.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import threading
import time


HERE = Path(__file__).resolve().parent
SAT_SEARCH = HERE.parent
ROOT = SAT_SEARCH.parent
STOP_PATH = Path(tempfile.gettempdir()) / f"pnp-l1343-case-b-{os.getpid()}.stop"
STOP_PATH.unlink(missing_ok=True)
os.environ["CUBE_SEARCH_STOP_FILE"] = str(STOP_PATH)
sys.path.insert(0, str(SAT_SEARCH))

import cube_search as cs
import l1343_full as shard


PARENT_G = 19
PIECE = (1, 1, 4)
CASE = "b"


def source_hashes():
    names = ("experiments/l1343_case_b_solver_probe.py", "l1343_full.py", "cube_search.py", "rulesets.py")
    return {name: hashlib.sha256((SAT_SEARCH / name).read_bytes()).hexdigest() for name in names}


def case_args(solver_name, extra_fixgates=()):
    matches = [args for case, size, piece, args in shard.tasks_for(PARENT_G)
               if case == CASE and size == PARENT_G and tuple(piece) == PIECE]
    if len(matches) != 1:
        raise RuntimeError(f"expected one registered task for {CASE}:{PIECE}, found {len(matches)}")
    args = matches[0]
    flags = {**args[7], "reuse": False}
    if extra_fixgates:
        flags["fixgates"] = [*flags["fixgates"], *(tuple(gate) for gate in extra_fixgates)]
    return (*args[:3], solver_name, *args[4:7], flags)


def run_one(solver_name, conflicts, wall_cap, telemetry, extra_fixgates=()):
    args = case_args(solver_name, extra_fixgates)
    cs._SCACHE.clear()
    STOP_PATH.unlink(missing_ok=True)
    telemetry.parent.mkdir(parents=True, exist_ok=True)
    telemetry.write_text("", encoding="utf-8")
    solver_factory = cs.Solver
    calls = {"count": 0}
    active_solver = {"value": None}
    cap_interrupt = {"called": False, "error": None}
    started = time.perf_counter()

    def instrumented_solver(*solver_args, **solver_kwargs):
        solver = solver_factory(*solver_args, **solver_kwargs)
        active_solver["value"] = solver
        original = solver.solve_limited

        def measured_solve(*solve_args, **solve_kwargs):
            calls["count"] += 1
            index = calls["count"]
            solver.conf_budget(conflicts)
            before = solver.accum_stats() or {}
            start_row = {
                "event": "solver_call_start",
                "call": index,
                "seconds_since_run_start": round(time.perf_counter() - started, 4),
                "variables": solver.nof_vars(),
                "clauses": solver.nof_clauses(),
                "stats_before": before,
            }
            with telemetry.open("a", encoding="utf-8") as trace:
                trace.write(json.dumps(start_row) + "\n")
            t0 = time.perf_counter()
            answer = original(*solve_args, **solve_kwargs)
            elapsed = time.perf_counter() - t0
            after = solver.accum_stats() or {}
            row = {
                "event": "solver_call",
                "call": index,
                "answer": answer,
                "seconds": round(elapsed, 4),
                "seconds_since_run_start": round(time.perf_counter() - started, 4),
                "variables": solver.nof_vars(),
                "clauses": solver.nof_clauses(),
                "conflicts": after.get("conflicts", 0) - before.get("conflicts", 0),
                "decisions": after.get("decisions", 0) - before.get("decisions", 0),
                "propagations": after.get("propagations", 0) - before.get("propagations", 0),
            }
            with telemetry.open("a", encoding="utf-8") as trace:
                trace.write(json.dumps(row) + "\n")
            return answer

        solver.solve_limited = measured_solve
        return solver

    def interrupt_at_wall_cap():
        STOP_PATH.write_text("bounded case-B solver probe wall cap\n", encoding="utf-8")
        solver = active_solver["value"]
        if solver is not None:
            try:
                solver.interrupt()
                cap_interrupt["called"] = True
            except Exception as exc:  # some backends expose but do not implement interrupt()
                cap_interrupt["error"] = f"{type(exc).__name__}: {exc}"

    timer = threading.Timer(wall_cap, interrupt_at_wall_cap)
    timer.daemon = True
    timer.start()
    try:
        cs.Solver = instrumented_solver
        _, raw_status, circuit, seconds, stats = cs.run_cube(args)
    finally:
        cs.Solver = solver_factory
        timer.cancel()
        timer.join(timeout=1.0)
    elapsed = time.perf_counter() - started
    wall_capped = STOP_PATH.exists() or elapsed > wall_cap
    status = raw_status
    if wall_capped:
        status = "TIMEOUT" if raw_status == "STOPPED" else "LATE_RESULT_AFTER_CAP"
    if circuit is not None:
        n = shard.n
        masks = shard.MASKS
        valid = all(cs.evaluate(n, circuit, row) == any(row & mask == mask for mask in masks)
                    for row in range(1 << n))
        if not valid:
            raise AssertionError("solver witness failed the full 11-input check")
    else:
        valid = None
    return {
        "solver": solver_name,
        "conflicts_per_solve_call": conflicts,
        "wall_cap_seconds": wall_cap,
        "status": status,
        "raw_solver_status": raw_status,
        "wall_seconds": round(elapsed, 4),
        "run_cube_seconds": round(seconds, 4),
        "solve_calls": calls["count"],
        "direct_interrupt": cap_interrupt,
        "stats": stats,
        "full_function_witness_check": valid,
        "circuit": circuit,
        "telemetry": str(telemetry),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--solvers", nargs="+", choices=("maplechrono", "maplecm"),
                        default=("maplechrono", "maplecm"))
    parser.add_argument("--conflicts", type=int, default=20_000)
    parser.add_argument("--wall-cap", type=float, default=15.0)
    args = parser.parse_args()
    if args.conflicts < 1 or args.wall_cap <= 0:
        parser.error("conflict and wall caps must be positive")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    if args.output.exists():
        parser.error(f"output already exists: {args.output}")

    task = case_args("maplechrono")
    record = {
        "schema": "l1343-case-b-solver-probe/1",
        "decision": "Compare bounded SAT progress on the previously untouched case-B survivor.",
        "scope": {
            "problem": "L-meta-1343 shard 2, size-19 case B",
            "piece": "b:1-1-4",
            "input_count": shard.n,
            "edges": [list(edge) for edge in shard.EDGES],
            "exact_gate_budget": task[2],
            "basis": "monotone fan-in-two AND/OR",
            "pinned_prefix": [[1, 6, 9], [1, 7, 10], [1, 1, 4]],
            "active_fast_rules": sorted(key for key, value in task[7].items()
                                         if key not in ("fixgates", "colex_from", "portcosts")
                                         and value is not False and value is not None),
        },
        "settings": {"conflicts_per_solve_call": args.conflicts, "wall_cap_seconds": args.wall_cap,
                     "parallel_solver_jobs": 1},
        "sources": source_hashes(),
        "results": [],
        "interpretation": "TIMEOUT, STOPPED, and LATE_RESULT_AFTER_CAP remain open. An UNSAT result is a solver verdict for this exact cube only; a witness is independently checked on all inputs.",
    }
    for solver_name in args.solvers:
        telemetry = args.output.parent / f"{args.output.stem}_{solver_name}_telemetry.jsonl"
        result = run_one(solver_name, args.conflicts, args.wall_cap, telemetry)
        record["results"].append(result)
        args.output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"solver": solver_name, "status": result["status"],
                          "wall_seconds": result["wall_seconds"], "stats": result["stats"],
                          "telemetry": result["telemetry"]}), flush=True)


if __name__ == "__main__":
    main()

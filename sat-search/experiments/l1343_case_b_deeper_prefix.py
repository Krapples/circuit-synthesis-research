"""Apply the exact ordered-prefix budget screen to the L1343 case-B survivor b:1-1-4."""

import argparse
import hashlib
import json
import math
from multiprocessing import Pool, TimeoutError
from pathlib import Path
import sys
import time


HERE = Path(__file__).resolve().parent
SAT_SEARCH = HERE.parent
ROOT = SAT_SEARCH.parent
sys.path.insert(0, str(SAT_SEARCH))
sys.path.insert(0, str(HERE))

import cube_search as cs
import l1343_full as shard
from l1343_deeper_prefix import within_ordered_budget


PARENT_G = 19
CASE = "b"
PARENT_GATE = (1, 1, 4)
BASE = next(args for case, size, gate, args in shard.tasks_for(PARENT_G)
            if case == CASE and size == PARENT_G and tuple(gate) == PARENT_GATE)
BUDGET = BASE[2]
PREFIX = (BASE[4], *(tuple(gate[1:]) for gate in BASE[7]["fixgates"]))
MASKS = tuple(shard.MASKS)


def candidates():
    """Next typed gates in the repository's colex order after the pinned B prefix."""
    width = shard.n + len(PREFIX)
    last = PREFIX[-1]
    last_key = (last[2], last[1])
    for right in range(width):
        for left in range(right):
            if (right, left) >= last_key:
                for op in (0, 1):
                    yield op, left, right


def source_hashes():
    names = ("experiments/l1343_case_b_deeper_prefix.py", "experiments/l1343_deeper_prefix.py",
             "l1343_full.py", "cube_search.py", "partial_ordered.py")
    return {name: hashlib.sha256((SAT_SEARCH / name).read_bytes()).hexdigest() for name in names}


def screen_one(job):
    gate, mode = job
    start = time.perf_counter()
    prefix = (*PREFIX, gate)
    mandatory, positives, negatives = cs.prefix_boundary(shard.n, MASKS, prefix)
    threshold_start = time.perf_counter()
    threshold_open = within_ordered_budget(shard.n + len(prefix), mandatory, positives, negatives,
                                           BUDGET - len(prefix))
    threshold_seconds = time.perf_counter() - threshold_start
    result = {
        "event": "screen",
        "gate": list(gate),
        "threshold_status": "OPEN" if threshold_open else "EXCLUDED",
        "threshold_seconds": round(threshold_seconds, 6),
        "prefix_boundary_seconds": round(threshold_start - start, 6),
    }
    if mode == "verify":
        exact_start = time.perf_counter()
        bound = cs.ordered_prefix_bound(shard.n, MASKS, prefix)
        exact_seconds = time.perf_counter() - exact_start
        exact_open = bound <= BUDGET
        result.update({
            "ordered_bound": bound if math.isfinite(bound) else "infeasible",
            "ordered_status": "OPEN" if exact_open else "EXCLUDED",
            "agreement": threshold_open == exact_open,
            "ordered_bound_seconds": round(exact_seconds, 6),
        })
    result["total_seconds"] = round(time.perf_counter() - start, 6)
    return result


def run(args):
    gates = list(candidates())
    if len(gates) != 168:
        raise AssertionError(f"expected 168 colex continuations, got {len(gates)}")
    jobs = [(gate, args.mode) for gate in gates]
    started = time.perf_counter()
    deadline = started + args.seconds
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x", encoding="utf-8", newline="\n") as output:
        def record(**row):
            output.write(json.dumps(row) + "\n")
            output.flush()

        record(event="start", question="Which next-gate choices extend the surviving case-B prefix within the exact ordered budget?",
               case=CASE, parent_gate=PARENT_GATE, prefix=PREFIX, total_budget=BUDGET,
               remaining_after_candidate=BUDGET - len(PREFIX) - 1, mode=args.mode,
               candidates=len(gates), workers=args.workers, seconds_limit=args.seconds,
               sources=source_hashes())
        pool = Pool(args.workers)
        finished = 0
        try:
            results = pool.imap_unordered(screen_one, jobs)
            while finished < len(jobs):
                remaining = deadline - time.perf_counter()
                if remaining <= 0:
                    break
                try:
                    row = results.next(timeout=remaining)
                except TimeoutError:
                    break
                record(**row)
                finished += 1
        finally:
            if finished == len(jobs):
                pool.close()
            else:
                pool.terminate()
            pool.join()
        record(event="end", finished=finished, remaining=len(jobs) - finished,
               elapsed_seconds=round(time.perf_counter() - started, 4))

    rows = [json.loads(line) for line in args.output.read_text(encoding="utf-8").splitlines()]
    screens = [row for row in rows if row.get("event") == "screen"]
    summary = {"finished": len(screens),
               "threshold_open": sum(row["threshold_status"] == "OPEN" for row in screens),
               "threshold_excluded": sum(row["threshold_status"] == "EXCLUDED" for row in screens)}
    if args.mode == "verify":
        summary["agreements"] = sum(row["agreement"] for row in screens)
        summary["mismatches"] = sum(not row["agreement"] for row in screens)
    print(json.dumps(summary), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--mode", choices=("threshold", "verify"), default="threshold",
                        help="threshold uses the optimized exact decision; verify also evaluates the full bound")
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--seconds", type=float, default=90)
    args = parser.parse_args()
    if args.workers < 1 or args.seconds <= 0:
        parser.error("workers and seconds must be positive")
    run(args)


if __name__ == "__main__":
    main()

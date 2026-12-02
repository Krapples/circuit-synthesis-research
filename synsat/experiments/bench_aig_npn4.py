"""Matched development screen on exact free-NOT AIG synthesis CNFs.

Selected NPN4 targets are previously measured hard development cases, not a held-out set.
For this fixed-CNF backend control, use the recorded PySAT MapleChrono run as the
baseline, then compare SynSat's reduction policies on identical phase_budget_cnf
encodings and deterministic clause permutations. This does not rank synthesis engines.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import random
import sys
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SYNSAT = HERE.parent
ROOT = SYNSAT.parent
SAT = ROOT / "sat-search"
sys.path.insert(0, str(ROOT / ".scratch-sat"))
sys.path.insert(0, str(SAT / "verify"))
sys.path.insert(0, str(SAT / "experiments"))
sys.path.insert(0, str(SAT / "theory"))
sys.path.insert(0, str(SAT / "baselines"))
sys.path.insert(0, str(SYNSAT / "bindings"))
sys.path.insert(0, str(HERE))

from phase_budget_cnf import encode, decode
from certify_synthesis import check_proof
from synsat_adapter import SynSatSolver
from run_baselines import verify as verify_aig
import pysat
from pysat.solvers import Solver as PySatSolver

TARGETS = {"npn4-0116", "npn4-0168", "npn4-016a"}
SEEDS = (11, 23, 37)
POLICIES = ("lbd", "size", "scope")


class ScopePool:
    """Role view over phase_budget_cnf's deterministic allocation order.

    Gate-row variables and operation selectors carry semantic tags. Phase, inversion,
    and sequential-cardinality variables retain auxiliary/read tags where applicable.
    """

    def __init__(self, cnf, meta, n, b, positives, negatives):
        self.top = cnf.n
        self.items = {1: ("constant",)}
        for wire, variable in enumerate(meta["phase"]):
            self.items[variable] = ("phase", wire)
        for wire, variable in enumerate(meta["inverters"]):
            self.items[variable] = ("uses", wire)

        anchor = meta["anchor"]
        rows = [row for row in range(1 << n)
                if row != anchor and ((positives | negatives) >> row) & 1]
        cursor = meta["inverters"][-1] + 1
        for gate, choices in enumerate(meta["gates"], start=n):
            for row in rows:
                self.items[cursor] = ("v", gate, row)
                cursor += 1
            for selector, operation in choices.items():
                if selector != cursor:
                    raise AssertionError("unexpected phase_budget_cnf selector allocation")
                self.items[selector] = ("c", gate, operation)
                cursor += 1
            # CNF.exactly_one adds one sequential prefix variable per nonfirst selector.
            for index in range(max(0, len(choices) - 1)):
                self.items[cursor] = ("amo", gate, index)
                cursor += 1
        if cursor != cnf.n + 1:
            raise AssertionError(f"scope tag allocation ended at {cursor}, CNF has {cnf.n} vars")

    def obj(self, variable):
        return self.items.get(variable)


def load_cases(target_filter=None):
    hard_path = SAT / "results" / "baselines" / "hard_npn4.jsonl"
    minima_path = SAT / "results" / "baselines" / "screen_npn4_clean.jsonl"
    hard = {}
    with hard_path.open(encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            if row["name"] in TARGETS:
                hard[row["name"]] = row
    sizes = {name: set() for name in TARGETS}
    with minima_path.open(encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            if row.get("name") in sizes and row.get("status") == "OPTIMAL" and row.get("verified") is True:
                sizes[row["name"]].add(int(row["size"]))
    cases = []
    for name in sorted(TARGETS):
        if name not in hard or len(sizes[name]) != 1:
            raise RuntimeError(f"missing a unique verified free-NOT AIG minimum for {name}: {sizes.get(name)}")
        row = hard[name]
        cases.append({"name": name, "n": int(row["n"]), "tt": int(row["tt"], 16),
                      "tt_hex": row["tt"], "minimum": sizes[name].pop()})
    if target_filter:
        cases = [case for case in cases if case["name"] == target_filter]
        if not cases:
            raise ValueError(f"unknown target filter: {target_filter}")
    return cases


def build_cnf(case, budget):
    n = case["n"]
    full = (1 << (1 << n)) - 1
    positives = case["tt"]
    negatives = full ^ positives
    cnf, meta = encode(n, budget, n + budget, positives, negatives)
    return cnf, meta, ScopePool(cnf, meta, n, budget, positives, negatives)


def aig_witness(n, meta, assignment):
    """Convert counted-NOT decoder output to the external AIG checker format."""
    circuit, output = decode(n, meta, assignment)
    literals = {wire: (wire, 0) for wire in range(n)}
    gates = []
    for wire, gate in enumerate(circuit, start=n):
        if gate[0] == "NOT":
            node, polarity = literals[gate[1]]
            literals[wire] = (node, polarity ^ 1)
            continue
        op, left, right = gate
        (a, inv_a), (b, inv_b) = literals[left], literals[right]
        table = 0
        for row in range(4):
            x = (row & 1) ^ inv_a
            y = ((row >> 1) & 1) ^ inv_b
            value = (x & y) if op == "AND" else (x | y)
            table |= value << row
        node = n + len(gates)
        gates.append([table, a, b])
        literals[wire] = (node, 0)
    node, inverted = literals[output]
    return gates, [node, inverted]


def solve_formula(kind, policy, clauses, pool, timeout, proof=False):
    if kind == "maplechrono":
        solver = PySatSolver(name="maplechrono", bootstrap_with=clauses, with_proof=proof)
    else:
        solver = SynSatSolver(bootstrap_with=clauses, pool=pool, n_inputs=4,
                              reduce_policy=policy)
        if proof:
            solver.set_proof_enabled(True)
    timer = threading.Timer(timeout, solver.interrupt)
    started = time.perf_counter()
    timer.start()
    try:
        answer = solver.solve_limited(expect_interrupt=True)
        elapsed = time.perf_counter() - started
        stats = solver.accum_stats() if hasattr(solver, "accum_stats") else None
        model = solver.get_model() if answer is True else None
        proof_lines = solver.get_proof() if answer is False and proof else []
        return answer, elapsed, stats, model, proof_lines
    finally:
        timer.cancel()
        # cancel() does not stop a callback already running; without join()
        # interrupt() could touch the native handle after delete() freed it.
        timer.join()
        solver.delete()


def run_one(case, budget, seed, kind, policy, timeout):
    started = time.perf_counter()
    cnf, meta, pool = build_cnf(case, budget)
    clauses = [list(clause) for clause in cnf.clauses]
    random.Random(seed).shuffle(clauses)
    encoded_sha = hashlib.sha256(json.dumps(clauses, separators=(",", ":")).encode("ascii")).hexdigest()
    answer, solve_seconds, stats, model, _ = solve_formula(kind, policy, clauses, pool, timeout)
    wall_seconds = time.perf_counter() - started
    status = "UNKNOWN" if answer is None else "SAT" if answer else "UNSAT"
    expected = "SAT" if budget >= case["minimum"] else "UNSAT"
    witness_ok = None
    aig_gates = None
    if answer is True:
        aig_gates, output = aig_witness(case["n"], meta, {lit for lit in model if lit > 0})
        witness_ok = len(aig_gates) == budget and verify_aig(
            case["n"], case["tt"], (1 << (1 << case["n"])) - 1, aig_gates, output)
        if not witness_ok:
            raise AssertionError(f"AIG witness checker rejected {case['name']} G={budget}: {aig_gates}, {output}")
    return {
        "target": case["name"], "tt_hex": case["tt_hex"], "minimum": case["minimum"],
        "budget": budget, "seed": seed,
        "solver": "maplechrono" if kind == "maplechrono" else f"synsat-{policy}",
        "status": status, "expected": expected, "answer_matches_minimum": status == expected,
        "witness_verified": witness_ok, "binary_gate_count": len(aig_gates) if aig_gates is not None else None,
        "wall_seconds": wall_seconds, "solve_seconds": solve_seconds,
        "variables": cnf.n, "clauses": len(cnf.clauses), "cnf_sha256": encoded_sha,
        "solver_stats": stats, "timeout_seconds": timeout, "proof_checked": False,
    }


def proof_check(case, budget, seed, policy, timeout):
    started = time.perf_counter()
    cnf, _, pool = build_cnf(case, budget)
    clauses = [list(clause) for clause in cnf.clauses]
    random.Random(seed).shuffle(clauses)
    answer, elapsed, _, _, proof = solve_formula("synsat", policy, clauses, pool, timeout, proof=True)
    if answer is None:
        return {"target": case["name"], "budget": budget, "policy": policy, "seed": seed,
                "status": "UNKNOWN", "proof_seconds": elapsed,
                "reason": "proof-enabled solve reached its interrupt cap"}
    if answer is True:
        raise RuntimeError(f"proof query found SAT below recorded minimum: {case['name']} G={budget}")
    if not proof:
        raise RuntimeError(f"completed UNSAT query emitted no proof: {case['name']} G={budget}; policy={policy}")
    steps = check_proof(cnf.n, clauses, proof)
    output_dir = ROOT / "benchmarks" / "results" / "synsat" / "synsat_aig_dev_20261128" / "proofs"
    output_dir.mkdir(parents=True, exist_ok=True)
    path = output_dir / f"{case['name']}_g{budget}_{policy}_seed{seed}.drup"
    path.write_text("\n".join(proof) + "\n", encoding="ascii")
    return {"target": case["name"], "budget": budget, "policy": policy, "seed": seed,
            "status": "UNSAT", "rup_steps": steps, "variables": cnf.n,
            "clauses": len(cnf.clauses), "proof_seconds": elapsed,
            "proof_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "proof_path": str(path.relative_to(ROOT)).replace("\\", "/"),
            "total_seconds": time.perf_counter() - started}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--stage", choices=("baseline", "synsat"), required=True)
    parser.add_argument("--target", choices=sorted(TARGETS))
    parser.add_argument("--budget", type=int, help="run only one of the target's M-1 or M budgets")
    parser.add_argument("--seed", type=int, choices=SEEDS, help="run only one registered clause-order seed")
    parser.add_argument("--timeout", type=float, default=10.0)
    parser.add_argument("--proof-timeout", type=float, default=30.0)
    parser.add_argument("--proof-check", action="store_true")
    parser.add_argument("--output-dir", type=Path,
                        help="write run files outside the canonical result directory")
    parser.add_argument("--auto-cap", action="store_true",
                        help="for SynSat, use max(10 s, 1.5 x matched MapleChrono wall time) per query")
    args = parser.parse_args()
    if args.timeout <= 0 or args.proof_timeout <= 0:
        parser.error("timeouts must be positive")
    if args.auto_cap and args.stage != "synsat":
        parser.error("--auto-cap applies only to the SynSat stage")
    cases = load_cases(args.target)
    seeds = (args.seed,) if args.seed is not None else SEEDS
    if args.budget is not None:
        valid_budgets = {budget for case in cases for budget in (case["minimum"] - 1, case["minimum"])}
        if args.budget not in valid_budgets:
            parser.error(f"--budget must be one of the selected M-1/M budgets: {sorted(valid_budgets)}")
    output_dir = (args.output_dir or
                  ROOT / "benchmarks" / "results" / "synsat" / "synsat_aig_dev_20261128").resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    selected_cases = [{key: value for key, value in case.items() if key != "tt"}
                      for case in load_cases()]
    manifest = {
        "schema": "synsat-aig-npn4-screen/1",
        "question": "On matched exact free-NOT AIG CNFs, does SynSat's LBD, size, or circuit-scope policy reduce solve time relative to MapleChrono?",
        "decision": "Development screen only; do not change production defaults or claim general superiority.",
        "corpus_status": "previously measured hard development targets, not held out",
        "basis": "AIG size: exactly b two-input AND/OR nodes, free NOT/complemented edges, no XOR; n+b inverter-source budget as in baselines/runners.py:free_not_sat",
        "encoding": "sat-search/theory/phase_budget_cnf.py:encode",
        "targets": selected_cases,
        "budgets": "minimum - 1 (expected UNSAT) and minimum (expected SAT)",
        "seeds": list(SEEDS),
        "clause_order": "random.Random(seed).shuffle over the same CNF clause list for every configuration",
        "baseline": "PySAT MapleChrono, selected for PySAT drivers in workflow/SEARCH_WORKFLOW.md",
        "challengers": [f"SynSat-{policy}" for policy in POLICIES],
        "caps_seconds": ({"baseline_probe": args.timeout,
                          "challenger_policy": "max(10 s, 1.5 x matched MapleChrono wall time)"
                          if args.auto_cap else args.timeout,
                          "proof_check": args.proof_timeout}),
        "environment": {"python": sys.version, "platform": platform.platform(),
                        "processor": platform.processor(),
                        "python_sat": getattr(pysat, "__version__", "unknown")},
        "validation": "SAT AIG circuits are independently re-simulated with baselines/run_baselines.py:verify. Optional separate UNSAT runs generate and RUP-check SynSat proofs; proof generation is excluded from timings.",
        "inputs_sha256": {
            "hard_npn4.jsonl": sha256(SAT / "results" / "baselines" / "hard_npn4.jsonl"),
            "screen_npn4_clean.jsonl": sha256(SAT / "results" / "baselines" / "screen_npn4_clean.jsonl"),
            "phase_budget_cnf.py": sha256(SAT / "theory" / "phase_budget_cnf.py"),
            "phase_budget_synthesis.py": sha256(SAT / "theory" / "phase_budget_synthesis.py"),
            "run_baselines.py": sha256(SAT / "baselines" / "run_baselines.py"),
            "synsat.cpp": sha256(SYNSAT / "cdcl" / "synsat.cpp"),
            "synsat.dll": sha256(SYNSAT / "build" / "Release" / "synsat.dll"),
            "bench_aig_npn4.py": sha256(HERE / "bench_aig_npn4.py"),
            "summarize_aig_npn4.py": sha256(HERE / "summarize_aig_npn4.py"),
        },
    }
    (output_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    output = output_dir / f"{args.stage}_{args.target or 'all'}{'_autocap' if args.auto_cap else ''}.jsonl"
    configs = [("maplechrono", "maplechrono")] if args.stage == "baseline" else [
        ("synsat", policy) for policy in POLICIES]
    total = len(cases) * (1 if args.budget is not None else 2) * len(seeds) * len(configs)
    done = 0
    with output.open("w", encoding="utf-8") as stream:
        for case in cases:
            budgets = (case["minimum"] - 1, case["minimum"])
            if args.budget is not None:
                budgets = (args.budget,)
            for budget in budgets:
                for seed in seeds:
                    for kind, policy in configs:
                        effective_timeout = args.timeout
                        baseline_wall = None
                        if args.auto_cap:
                            baseline_path = output_dir / f"baseline_{case['name']}.jsonl"
                            baseline_rows = [json.loads(line) for line in
                                             baseline_path.read_text(encoding="utf-8").splitlines()
                                             if line.strip()]
                            baseline = next((row for row in baseline_rows
                                             if row["budget"] == budget and row["seed"] == seed
                                             and row["solver"] == "maplechrono"), None)
                            if baseline is None:
                                raise RuntimeError(f"missing baseline row: {case['name']} G={budget} seed={seed}")
                            baseline_wall = float(baseline["wall_seconds"])
                            effective_timeout = max(10.0, 1.5 * baseline_wall)
                        result = run_one(case, budget, seed, kind, policy, effective_timeout)
                        if baseline_wall is not None:
                            result["baseline_wall_seconds"] = baseline_wall
                            result["cap_policy"] = "max(10 s, 1.5 x matched MapleChrono wall time)"
                        stream.write(json.dumps(result, sort_keys=True) + "\n")
                        stream.flush()
                        done += 1
                        print(json.dumps({"done": done, "total": total, "target": case["name"],
                                          "budget": budget, "seed": seed, "solver": result["solver"],
                                          "status": result["status"],
                                          "cap": round(result["timeout_seconds"], 3),
                                          "seconds": round(result["wall_seconds"], 4),
                                          "matched": result["answer_matches_minimum"]}), flush=True)
                        if result["status"] != "UNKNOWN" and not result["answer_matches_minimum"]:
                            raise RuntimeError(f"definitive answer disagrees with the recorded minimum: {result}")
    if args.proof_check and args.stage == "synsat":
        proof_path = output_dir / f"proofs_{args.target or 'all'}.jsonl"
        timed = [json.loads(line) for line in output.read_text(encoding="utf-8").splitlines() if line.strip()]
        with proof_path.open("w", encoding="utf-8") as stream:
            for case in cases:
                for policy in POLICIES:
                    candidate = next((row for row in timed
                                      if row["target"] == case["name"]
                                      and row["budget"] == case["minimum"] - 1
                                      and row["solver"] == f"synsat-{policy}"
                                      and row["status"] == "UNSAT"), None)
                    if candidate is None:
                        record = {"target": case["name"], "budget": case["minimum"] - 1,
                                  "policy": policy, "status": "SKIPPED",
                                  "reason": "no completed SynSat UNSAT timing sample to certify"}
                    else:
                        record = proof_check(case, case["minimum"] - 1, candidate["seed"],
                                             policy, args.proof_timeout)
                    stream.write(json.dumps(record, sort_keys=True) + "\n")
                    stream.flush()
                    print(json.dumps({"proof_status": record["status"], "target": record["target"],
                                      "policy": policy, "rup_steps": record.get("rup_steps")}), flush=True)
    print(f"RESULTS {output.relative_to(ROOT)}", flush=True)


if __name__ == "__main__":
    main()

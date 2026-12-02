#!/usr/bin/env python3
"""Paired Percy CEGAR vs the frozen Percy-like SynSat synthesis profile.

Benchmarks the 165 essential four-input NPN classes, a selected diverse
five/six-input corpus, and a complete cross-family five/eight-input corpus. One worker owns one target
and runs the two solvers serially under matched wall caps. SynSat's predictive
time limit is intentionally omitted; only the outer hard timeout applies.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SAT = ROOT / "sat-search"
OUT = ROOT / "benchmarks" / "results" / "synsat" / "synsat_percy_frontend_parity_20261201"
PROFILE = [
    "--cegar-order", "first", "--initial-rows", "1", "--cegar-refine", "single",
    "--cardinality", "sequential", "--operator-order", "percy", "--truth-table-ops",
    "--colex-fanins", "--no-basic-noreapply", "--symvar", "--dynamic-simulation-vars",
    "--cubes", "0",
]
VARIANTS = {
    "baseline": [],
    "complexity-bounds": ["--complexity-bounds"],
    "cofactor-reader-caps": ["--cofactor-reader-caps", "--reader-subsets", "2"],
    # Minimum-preserving only; this may not be used for fixed-budget or
    # pinned-prefix claims. It remains an experimental comparison variant.
    "full-noreapply-minimum": ["--full-noreapply"],
    # Sol-reviewed signed reconvergence exclusions; minimum search only.
    "signed-noreapply-minimum": ["--signed-reconvergence-noreapply"],
    "signed-blocking-literals": ["--signed-reconvergence-noreapply", "--blocking-literals"],
    "signed-dynamic-lbd": ["--signed-reconvergence-noreapply", "--restart", "dynamic-lbd"],
    "signed-tiered-lbd": ["--signed-reconvergence-noreapply", "--reduce", "tiered-lbd",
                           "--reduce-increment", "300"],
    "signed-factored-mux": ["--signed-reconvergence-noreapply", "--factored-mux"],
    "constructive": ["--constructive"],
    "recursive-constructive": ["--recursive-constructive"],
}


def load_targets(kind: str) -> list[dict]:
    if kind == "npn4":
        path = SAT / "results" / "baselines" / "screen_npn4_clean.jsonl"
        rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
        candidates = {}
        for row in rows:
            name = row["name"]
            # NPN4 includes representatives embedded in four variables with
            # support 2, 3, or 4; omit only the two constant classes.
            if row.get("n") not in (2, 3, 4) or row.get("family") != "npn4":
                continue
            candidates.setdefault(name, []).append(row)
        targets = {}
        for name, candidates_for_name in candidates.items():
            ref = next((row for row in candidates_for_name
                        if row.get("tool") == "percy-cegar-satoko"
                        and row.get("status") == "OPTIMAL" and row.get("verified") is True), None)
            tt = name.removeprefix("npn4-")
            targets[name] = {"name": name, "family": "npn4", "n": 4,
                             "essential_inputs": next((r.get("n") for r in candidates_for_name
                                                       if r.get("n") in (2, 3, 4)), None),
                             "tt": tt,
                             "known_minimum": ref.get("size") if ref else None,
                             "source": path.name}
        if len(targets) != 165:
            raise RuntimeError(f"expected 165 nonconstant NPN4 classes, found {len(targets)}")
        return list(targets.values())
    if kind == "n5n8":
        path = SAT / "results" / "synthesis_cases.json"
        rows = json.loads(path.read_text(encoding="utf-8"))
        targets = []
        for row in rows:
            n = int(row["n"])
            if not 5 <= n <= 8 or int(row["known"]) != (1 << (1 << n)) - 1:
                continue
            truth = int(row["truth"])
            # Preserve source-corpus provenance only after checking its supplied
            # construction independently over the complete truth table.
            values = [sum(((assignment >> i) & 1) << assignment
                          for assignment in range(1 << n)) for i in range(n)]
            source_witness = row["witness"]
            for op, a, b in source_witness["gates"]:
                if op == 0:
                    values.append(values[a] & values[b])
                elif op == 1:
                    values.append(values[a] | values[b])
                elif op == 2 and a == b:
                    values.append(((1 << (1 << n)) - 1) ^ values[a])
                else:
                    raise ValueError(f"invalid corpus witness gate for {row['name']}: {(op, a, b)}")
            if values[int(source_witness["output"])] != truth:
                raise ValueError(f"corpus witness failed full-table verification: {row['name']}")
            support = 0
            for i in range(n):
                if any(((truth >> assignment) & 1) !=
                       ((truth >> (assignment | (1 << i))) & 1)
                       for assignment in range(1 << n) if not (assignment & (1 << i))):
                    support += 1
            width = (1 << n) // 4
            targets.append({"name": row["name"], "family": row["family"], "n": n,
                            "essential_inputs": support,
                            "tt": f"{truth:0{width}x}", "known": f"{int(row['known']):0{width}x}",
                            "source": path.name,
                            "source_witness_gates": len(source_witness["gates"]),
                            "source_witness_verified": True,
                            "source_witness": source_witness})
        expected = 72
        if len(targets) != expected:
            raise RuntimeError(f"expected {expected} complete n=5..8 targets, found {len(targets)}")
        return targets
    path = SAT / "results" / "baselines" / "corpus_sample.jsonl"
    rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    # This frozen cross-family sample includes five- and six-input targets across
    # graph, comparator, parity, threshold, and mux families.
    selected = {
        5: {"comparator-07", "parity-5", "read-once-07", "graph-01", "hypergraph-07"},
        6: {"exactly-3-of-6", "threshold-6-4", "graph-02", "hypergraph-03", "hypergraph-08"},
    }
    targets = [dict(row, source=path.name) for row in rows
               if row.get("n") in selected and row.get("name") in selected[row["n"]]]
    if len(targets) != 10:
        raise RuntimeError("five/six-input named corpus selection did not resolve to 10 targets")
    return targets


def independently_verify(target: dict, result: dict | None, percy: bool) -> bool | None:
    if not result or result.get("final") != "SAT":
        return None
    gates = result.get("chain", result.get("gates"))
    output = result.get("out")
    if gates is None or output is None:
        return False
    n, truth = target["n"], int(target["tt"], 16)
    for row in range(1 << n):
        inputs = [(row >> i) & 1 for i in range(n)]
        values = inputs
        for op, a, b in gates:
            values.append((int(op) >> (values[a] | (values[b] << 1))) & 1)
        output_wire = int(output[0]) - 1 if percy else int(output[0])
        if values[output_wire] ^ int(output[1]) != ((truth >> row) & 1):
            return False
    return True


def run(binary: Path, argv: list[str], cap: float, *, strict_external_cap: bool = False) -> dict:
    start = time.perf_counter()
    try:
        p = subprocess.run([str(binary), *argv], capture_output=True, text=True,
                           timeout=cap if strict_external_cap else cap + 5, check=False)
        stdout, stderr, code = p.stdout, p.stderr, p.returncode
        timed_out = False
    except subprocess.TimeoutExpired as exc:
        stdout = exc.stdout or ""
        stderr = exc.stderr or ""
        if isinstance(stdout, bytes): stdout = stdout.decode("utf-8", "replace")
        if isinstance(stderr, bytes): stderr = stderr.decode("utf-8", "replace")
        code, timed_out = None, True
    records, final, auxiliary = [], None, []
    for line in stdout.splitlines():
        try:
            record = json.loads(line)
        except json.JSONDecodeError:
            continue
        if "k" in record:
            records.append(record)
        if "final" in record:
            final = record
        if "constructive_attempts" in record:
            auxiliary.append(record)
    if final is None and timed_out:
        final = {"final": "UNKNOWN", "reason": "external_timeout"}
    return {"process_seconds": time.perf_counter() - start, "exit_code": code,
            "external_timeout": timed_out, "budgets": records, "final": final,
            "auxiliary": auxiliary,
            "stderr_tail": stderr[-1000:]}


def one(target: dict, percy_bin: Path, synsat_bin: Path, cap: float, seed: int,
        variant: str, skip_percy: bool) -> dict:
    n, tt = target["n"], target["tt"]
    max_gates = {4: 12, 5: 16, 6: 24, 7: 32, 8: 40}[n]
    # A sound universal lower bound for a nonconstant function with d essential
    # inputs is d-1 binary gates. For this benchmark use 1 to keep all gate
    # budgets visibly represented and avoid injecting mathematical cuts.
    percy_tt = tt.rjust((1 << n) // 4, "0")
    percy_args = ["--n", str(n), "--tt", percy_tt, "--solver", "satoko", "--method", "cegar",
                  "--start", "1", "--max", str(max_gates), "--seconds", str(cap)]
    if n <= 6:
        synsat_args = ["--n", str(n), "--tt", "0x" + tt, "--start", "1", "--max", str(max_gates),
                       "--seed", str(seed), *PROFILE, *VARIANTS[variant]]
        p = None if skip_percy else run(percy_bin, percy_args, cap)
        s = run(synsat_bin, synsat_args, cap, strict_external_cap=True)
    else:
        # The hexadecimal --tt option is uint64-limited. Use the exact complete
        # row table for n=7/8 so truth bits cannot be truncated or rejected.
        truth = int(tt, 16)
        with tempfile.TemporaryDirectory(prefix="synsat-percy-benchmark-") as td:
            table_path = Path(td) / "truth.table"
            table_path.write_text("".join(
                f"{row} {(truth >> row) & 1}\n" for row in range(1 << n)),
                encoding="ascii")
            synsat_args = ["--n", str(n), "--table-file", str(table_path),
                           "--start", "1", "--max", str(max_gates),
                           "--seed", str(seed), *PROFILE, *VARIANTS[variant]]
            p = None if skip_percy else run(percy_bin, percy_args, cap)
            s = run(synsat_bin, synsat_args, cap, strict_external_cap=True)
    if p is not None:
        p["witness_independently_verified"] = independently_verify(target, p["final"], True)
    s["witness_independently_verified"] = independently_verify(target, s["final"], False)
    for label, arm in (("percy", p), ("synsat", s)):
        if arm is None:
            continue
        if arm["final"] and arm["final"].get("final") == "SAT" and not arm["witness_independently_verified"]:
            raise RuntimeError(f"independent witness check failed: {target['name']} {label}")
    return {"target": target, "seed": seed, "variant": variant,
            "percy": p, "synsat": s}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kind", choices=("npn4", "n5n6", "n5n8"), required=True)
    ap.add_argument("--percy", type=Path, required=True)
    ap.add_argument("--synsat", type=Path, required=True)
    ap.add_argument("--cap", type=float, default=60.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--seeds", default="1", help="comma-separated SynSat seed list")
    ap.add_argument("--variant", choices=sorted(VARIANTS), default="baseline")
    ap.add_argument("--skip-percy", action="store_true",
                    help="run SynSat treatment only; compare to the frozen paired baseline afterward")
    ap.add_argument("--only", help="comma-separated target names for a bounded smoke run")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    if args.workers < 1 or args.workers > min(16, os.cpu_count() or 1):
        ap.error("workers must be between 1 and min(16, logical CPUs)")
    seeds = [int(s) for s in args.seeds.split(",")]
    targets = load_targets(args.kind)
    if args.only:
        chosen = set(args.only.split(","))
        targets = [target for target in targets if target["name"] in chosen]
        if len(targets) != len(chosen):
            ap.error("--only includes an unknown target name")
    output = args.output or OUT / f"paired-{args.kind}-{args.variant}.jsonl"
    output.parent.mkdir(parents=True, exist_ok=True)
    manifest = {"schema": "percy-like-paired-benchmark/1", "kind": args.kind,
                "baseline": "SynSat Percy-like v1 (frozen flags in PROFILE)",
                "synsat_variant": args.variant,
                "percy": "Satoko CEGAR, default symmetry settings, pinned local build",
                "percy_rerun": not args.skip_percy,
                "target_count": len(targets), "targets": targets, "synsat_seeds": seeds,
                "per_arm_wall_cap_seconds": args.cap,
                "percy_internal_cap_seconds": args.cap,
                "percy_outer_cleanup_grace_seconds": 5,
                "synsat_strict_outer_hard_cap_seconds": args.cap,
                "workers": args.workers, "max_workers_policy": "<=16 and <=logical CPU count",
                "predictive_stop": "disabled; SynSat receives no --time-limit",
                "synsat_input_encoding": "--tt HEX for n<=6; complete --table-file rows for n>=7",
                "synsat_profile": PROFILE,
                "max_gates_by_input_count": {"4": 12, "5": 16, "6": 24, "7": 32, "8": 40},
                "witness_validation": "all returned witnesses re-simulated independently over all 2^n rows",
                "files_sha256": {}}
    for name, path in (("percy", args.percy.resolve()), ("synsat", args.synsat.resolve())):
        manifest["files_sha256"][name] = hashlib.sha256(path.read_bytes()).hexdigest()
    mpath = output.with_suffix(".manifest.json")
    mpath.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    jobs = [(target, seed) for target in targets for seed in seeds]
    with output.open("w", encoding="utf-8") as stream:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = {pool.submit(one, target, args.percy.resolve(), args.synsat.resolve(),
                                   args.cap, seed, args.variant, args.skip_percy): (target, seed) for target, seed in jobs}
            done = 0
            for future in concurrent.futures.as_completed(futures):
                target, seed = futures[future]
                try:
                    row = future.result()
                except Exception as exc:
                    row = {"target": target, "seed": seed,
                           "error": f"{type(exc).__name__}: {exc}"}
                stream.write(json.dumps(row, sort_keys=True) + "\n")
                stream.flush()
                done += 1
                print(json.dumps({"done": done, "total": len(jobs), "target": row["target"]["name"],
                                  "seed": row["seed"], "error": row.get("error"),
                                  "percy": row.get("percy", {}).get("final") if row.get("percy") else None,
                                  "synsat": row.get("synsat", {}).get("final")}), flush=True)


if __name__ == "__main__":
    main()

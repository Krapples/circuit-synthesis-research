#!/usr/bin/env python3
"""Serial Percy/SynSat transfer screen on predefined complete five-input targets."""
from __future__ import annotations

import argparse
import json
import subprocess
import time
from pathlib import Path


TARGETS = [
    {"name": "read-once-07", "family": "read-once", "n": 5,
     "tt": "ffffeaaa", "start": 4, "max": 4},
    {"name": "hypergraph-07", "family": "hypergraph", "n": 5,
     "tt": "ecc0e000", "start": 4, "max": 7},
    {"name": "graph-01", "family": "graph", "n": 5,
     "tt": "ffecfea0", "start": 4, "max": 8},
]


def independently_checks_witness(tt_hex: str, n: int, final: dict | None) -> bool | None:
    if not final or final.get("final") != "SAT":
        return None
    percy_chain = "chain" in final
    gates = final.get("chain", final.get("gates"))
    output = final.get("out")
    if gates is None or output is None:
        return False
    truth = int(tt_hex, 16)
    for row in range(1 << n):
        inputs = [(row >> i) & 1 for i in range(n)]
        values = ([0] + inputs) if percy_chain else inputs
        for op, fanin0, fanin1 in gates:
            index = values[fanin0] | (values[fanin1] << 1)
            values.append((op >> index) & 1)
        value = values[output[0]] ^ output[1]
        if value != ((truth >> row) & 1):
            return False
    return True


def run(binary: Path, args: list[str], timeout: float) -> dict:
    start = time.perf_counter()
    timed_out = False
    try:
        proc = subprocess.run([str(binary), *args], capture_output=True, text=True,
                              timeout=timeout, check=False)
        stdout, stderr, code = proc.stdout, proc.stderr, proc.returncode
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        stdout = exc.stdout or ""
        stderr = exc.stderr or ""
        if isinstance(stdout, bytes):
            stdout = stdout.decode("utf-8", errors="replace")
        if isinstance(stderr, bytes):
            stderr = stderr.decode("utf-8", errors="replace")
        code = None
    wall = time.perf_counter() - start
    records = []
    for line in stdout.splitlines():
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if "k" in value:
            records.append({
                "k": value["k"], "status": value.get("status"),
                "seconds": value.get("seconds", value.get("elapsed")),
                "rows": value.get("rows", value.get("cegar_rows")),
                "variables": value.get("variables", value.get("vars")),
                "clauses": value.get("clauses"),
                "conflicts": value.get("conflicts"),
                "decisions": value.get("decisions"),
                "propagations": value.get("propagations"),
            })
        elif "final" in value:
            final = value
    final_record = locals().get("final", {"final": "UNKNOWN", "reason": "external_timeout"}
                                 if timed_out else None)
    return {
        "process_seconds": wall,
        "exit_code": code,
        "external_timeout": timed_out,
        "budgets": records,
        "final": final_record,
        "stderr": stderr[-2000:],
    }


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--percy", required=True, type=Path)
    p.add_argument("--synsat", required=True, type=Path)
    p.add_argument("--cap", type=float, default=30.0)
    p.add_argument("--output", required=True, type=Path)
    args = p.parse_args()
    arms = []
    for target in TARGETS:
        tt = target["tt"]
        n, start, maximum = target["n"], target["start"], target["max"]
        percy_args = ["--n", str(n), "--tt", tt, "--solver", "satoko",
                      "--method", "cegar", "--start", str(start), "--max",
                      str(maximum), "--seconds", str(args.cap)]
        percy = run(args.percy.resolve(), percy_args, args.cap + 5.0)
        synsat_args = [
            "--n", str(n), "--tt", "0x" + tt, "--start", str(start),
            "--max", str(maximum), "--seed", "1", "--cegar-order", "first",
            "--initial-rows", "1", "--cegar-refine", "single", "--cardinality",
            "sequential", "--operator-order", "percy", "--truth-table-ops",
            "--colex-fanins", "--no-basic-noreapply", "--symvar",
            "--dynamic-simulation-vars", "--cubes", "0",
        ]
        synsat = run(args.synsat.resolve(), synsat_args, args.cap + 5.0)
        percy["witness_verified_by_driver"] = (
            percy["final"].get("verified") if percy["final"] else None)
        synsat["witness_independently_verified"] = independently_checks_witness(
            tt, n, synsat["final"])
        arms.append({"target": target, "percy": percy, "synsat_control": synsat})
    payload = {
        "schema": "synsat-percy-transfer-screen/1",
        "question": "Does the Percy-like SynSat frontend control transfer beyond comparator-07?",
        "corpus_status": "Cross-family transfer check; targets are new to this step's tuning, but come from the pre-existing corpus.",
        "basis": "Complete truth tables; free-NOT two-input AND AIG",
        "target_order": "serial, Percy CEGAR+Satoko then SynSat Percy-like control per target",
        "percy_revision": "3931696479a01d0065c84b3089b4fce52b7731fc",
        "synsat_profile": ["truth-table operators", "Percy operator rank", "colex fanins",
                           "all steps used", "symvar", "no basic no-reapplication",
                           "sequential exactly-one", "dynamic row variables", "single-row CEGAR",
                           "single solver; cubes off"],
        "cap_seconds": args.cap,
        "arms": arms,
        "limitations": ["one run per arm and target", "not a newly collected held-out corpus",
                         "cardinality and variable layouts still differ from Percy"],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps([
        {
            "target": arm["target"]["name"],
            "percy_final": arm["percy"]["final"],
            "percy_seconds": arm["percy"]["process_seconds"],
            "synsat_final": arm["synsat_control"]["final"],
            "synsat_seconds": arm["synsat_control"]["process_seconds"],
            "synsat_external_timeout": arm["synsat_control"]["external_timeout"],
        }
        for arm in arms
    ], indent=2))


if __name__ == "__main__":
    main()

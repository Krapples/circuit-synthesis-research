#!/usr/bin/env python3
"""Replay two fixed synthesis CNFs with the same SynSat backend, serially."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def cnf_size(path: Path) -> tuple[int, int]:
    with path.open("rt", encoding="ascii") as source:
        for line in source:
            if line.startswith("p cnf "):
                _, _, variables, clauses = line.split()
                return int(variables), int(clauses)
    raise ValueError(f"missing DIMACS header: {path}")


def replay(binary: Path, label: str, cnf: Path, repetition: int, timeout: float) -> dict:
    start = time.perf_counter()
    completed = subprocess.run(
        [str(binary), "--stats", str(cnf)],
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    elapsed = time.perf_counter() - start
    output = completed.stdout + completed.stderr
    verdict = "UNSAT" if "s UNSATISFIABLE" in output else (
        "SAT" if "s SATISFIABLE" in output else "UNKNOWN"
    )
    stats = {}
    for key, pattern in {
        "conflicts": r"\bconflicts\s+(\d+)",
        "decisions": r"\bdecisions\s+(\d+)",
        "propagations": r"\bpropagations\s+(\d+)",
    }.items():
        match = re.search(pattern, output)
        stats[key] = int(match.group(1)) if match else None
    variables, clauses = cnf_size(cnf)
    return {
        "formula": label,
        "cnf": str(cnf),
        "sha256": sha256(cnf),
        "variables": variables,
        "clauses": clauses,
        "repetition": repetition,
        "verdict": verdict,
        "exit_code": completed.returncode,
        "process_seconds": elapsed,
        **stats,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--synsat-cli", required=True, type=Path)
    parser.add_argument("--percy-cnf", required=True, type=Path)
    parser.add_argument("--synsat-cnf", required=True, type=Path)
    parser.add_argument("--repetitions", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=60.0)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    binary = args.synsat_cli.resolve()
    formulas = [("Percy-CEGAR", args.percy_cnf.resolve()),
                ("SynSat-matched-rows", args.synsat_cnf.resolve())]
    results = []
    for repetition in range(1, args.repetitions + 1):
        for label, cnf in formulas:
            results.append(replay(binary, label, cnf, repetition, args.timeout))
    payload = {
        "schema": "synsat-identical-cnf-replay/1",
        "backend": str(binary),
        "repetitions": args.repetitions,
        "timeout_seconds": args.timeout,
        "schedule": "serial, Percy formula then SynSat formula in each repetition",
        "results": results,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()

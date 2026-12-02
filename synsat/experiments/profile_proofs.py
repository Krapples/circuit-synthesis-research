"""Stress profile for proof-producing exact synthesis (synsat_synth_cli).

Questions this answers, per (case, mode, proof setting):
  * what proofs cost in solve time, budget by budget (proof on vs off);
  * how long the in-process DRUP check takes relative to the solve;
  * how large the certificates get (CNF clauses, DRUP lemmas and bytes);
  * the peak working set of the CLI process.

Every run gets a hard wall cap. Rows are appended to a JSONL file; a row with
the same (case, mode, proof, cap, binary hash) is never re-run.

    python -B profile_proofs.py --cli build/Release/synsat_synth_cli.exe \
        --out results.jsonl [--cases xor3,f17e8] [--modes plain,cubes] [--cap 120]
"""

import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def table(n, value, care=None):
    truth = care_mask = 0
    for row in range(1 << n):
        if care is None or care(row):
            care_mask |= 1 << row
            if value(row):
                truth |= 1 << row
    return truth, care_mask


def edge_function(vertices, edges):
    return table(vertices, lambda r: any((r >> u) & 1 and (r >> v) & 1 for u, v in edges))


def path(k):
    return [(i, i + 1) for i in range(k - 1)]


def cycle(k):
    return path(k) + [(k - 1, 0)]


def board(n, m, value):
    def one_hot(bits):
        return bits != 0 and bits & (bits - 1) == 0

    def entry(row):
        rows, cols = row & ((1 << n) - 1), row >> n
        return value(rows.bit_length() - 1, cols.bit_length() - 1)

    return table(n + m, entry, lambda r: one_hot(r & ((1 << n) - 1)) and one_hot(r >> n))


def full(n, truth):
    return truth, (1 << (1 << n)) - 1


# name -> (n, (truth, care), expected minimum or None, extra CLI flags)
CASES = {
    "xor3": (3, full(3, 0x96), 6, []),
    "maj3": (3, full(3, 0xE8), 4, []),
    "f17e8": (4, full(4, 0x17E8), 7, []),
    "f0f96": (4, full(4, 0x0F96), 7, []),
    "f1ee1": (4, full(4, 0x1EE1), 7, []),
    "xor4": (4, full(4, 0x6996), 9, []),
    "mono_P6": (6, edge_function(6, path(6)), 7, ["--monotone"]),
    "mono_P7": (7, edge_function(7, path(7)), 8, ["--monotone"]),
    "mono_C6": (6, edge_function(6, cycle(6)), 8, ["--monotone"]),
    "mono_C7": (7, edge_function(7, cycle(7)), 10, ["--monotone"]),
    "mono_boardA3x4": (7, board(3, 4, lambda u, v: not (u == v < 3)), 8, ["--monotone"]),
}

MODES = {
    "plain": ["--cubes", "0"],
    "cubes": ["--cubes", "11", "--cube-depth", "2"],
    "portfolio": ["--portfolio", "11"],
    "auto": ["--auto"],
}


class ProcessMemoryCounters(ctypes.Structure):
    _fields_ = [("cb", ctypes.c_ulong), ("PageFaultCount", ctypes.c_ulong),
                ("PeakWorkingSetSize", ctypes.c_size_t), ("WorkingSetSize", ctypes.c_size_t),
                ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                ("PagefileUsage", ctypes.c_size_t), ("PeakPagefileUsage", ctypes.c_size_t)]


def peak_working_set(process):
    """Peak working set of a finished Popen child (Windows), in bytes; None elsewhere."""
    if os.name != "nt":
        return None
    counters = ProcessMemoryCounters()
    counters.cb = ctypes.sizeof(counters)
    ok = ctypes.windll.psapi.GetProcessMemoryInfo(
        ctypes.c_void_p(int(process._handle)), ctypes.byref(counters), counters.cb)
    return counters.PeakWorkingSetSize if ok else None


def count_lemmas(path):
    lemmas = 0
    with open(path, "rb") as stream:
        for line in stream:
            if line.strip() and not line.startswith((b"c", b"d")):
                lemmas += 1
    return lemmas


def run_one(cli, case, mode, proof, cap, scratch):
    n, (truth, care), expected, extra = CASES[case]
    args = [str(cli), "--n", str(n), "--tt", hex(truth), "--care", hex(care), "--start", "1",
            "--max", str((expected or 12) + 1), *MODES[mode], *extra]
    stem = Path(scratch) / f"{case}-{mode}"
    if proof:
        args += ["--check-proofs", "--proof-prefix", str(stem)]
    begin = time.perf_counter()
    process = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    timed_out = False
    try:
        stdout, stderr = process.communicate(timeout=cap)
    except subprocess.TimeoutExpired:
        process.kill()
        stdout, stderr = process.communicate()
        timed_out = True
    wall = time.perf_counter() - begin
    peak = peak_working_set(process)
    budgets, final = [], None
    for line in stdout.splitlines():
        if not line.startswith("{"):
            continue
        record = json.loads(line)
        if "final" in record:
            final = record
        elif "k" in record:
            row = {key: record.get(key) for key in (
                "k", "status", "seconds", "conflicts", "rows", "variables", "clauses",
                "learned", "proof_check_seconds")}
            if record.get("proof_drup") and Path(record["proof_drup"]).exists():
                drup = Path(record["proof_drup"])
                row["drup_bytes"] = drup.stat().st_size
                row["drup_lemmas"] = count_lemmas(drup)
                row["cnf_bytes"] = Path(record["proof_cnf"]).stat().st_size
                drup.unlink()
                Path(record["proof_cnf"]).unlink()
            budgets.append(row)
    for leftover in Path(scratch).glob(f"{case}-{mode}*"):
        leftover.unlink()
    size = None
    if final and final.get("final") == "SAT":
        size = len(final.get("gates") or [])
    return {
        "case": case, "mode": mode, "proof": proof, "cap": cap, "wall": round(wall, 4),
        "timed_out": timed_out, "returncode": process.returncode,
        "peak_working_set_mb": round(peak / 2**20, 1) if peak else None,
        "minimum": size, "expected": expected,
        "final": final.get("final") if final else None,
        "error": stderr.strip()[-400:] if process.returncode not in (0, None) and not timed_out
        else None,
        "budgets": budgets,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cli", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--cases", default="xor3,maj3,f17e8")
    parser.add_argument("--modes", default="plain,cubes,portfolio,auto")
    parser.add_argument("--proof", default="off,on")
    parser.add_argument("--cap", type=float, default=120.0)
    options = parser.parse_args()
    cli = Path(options.cli).resolve()
    binary = hashlib.sha256(cli.read_bytes()).hexdigest()[:12]
    out = Path(options.out)
    done = set()
    if out.exists():
        for line in out.read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            done.add((row["case"], row["mode"], row["proof"], row["cap"], row["binary"]))
    with tempfile.TemporaryDirectory(prefix="synsat-profile-") as scratch:
        for case in options.cases.split(","):
            for mode in options.modes.split(","):
                for proof in (p == "on" for p in options.proof.split(",")):
                    key = (case, mode, proof, options.cap, binary)
                    if key in done:
                        continue
                    row = run_one(cli, case, mode, proof, options.cap, scratch)
                    row["binary"] = binary
                    with out.open("a", encoding="utf-8") as stream:
                        stream.write(json.dumps(row) + "\n")
                    unsat = [b for b in row["budgets"] if b["status"] == "UNSAT"]
                    check = sum(b.get("proof_check_seconds") or 0 for b in unsat)
                    print(f"{case:16} {mode:9} proof={'on ' if proof else 'off'} "
                          f"wall={row['wall']:8.2f}s check={check:7.2f}s "
                          f"peak={row['peak_working_set_mb']}MB min={row['minimum']} "
                          f"{'TIMEOUT' if row['timed_out'] else ''}{row['error'] or ''}",
                          flush=True)


if __name__ == "__main__":
    sys.exit(main())

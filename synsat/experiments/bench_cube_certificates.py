"""Benchmark the eight-gate XOR4 refutation with matched seeds and proof modes."""

import argparse
import ctypes
import ctypes.wintypes as win
import json
import random
import subprocess
import time
from pathlib import Path


class ProcessMemory(ctypes.Structure):
    _fields_ = [("size", win.DWORD), ("page_faults", win.DWORD)] + [
        (name, ctypes.c_size_t)
        for name in (
            "peak_working_set", "working_set", "peak_paged_pool", "paged_pool",
            "peak_nonpaged_pool", "nonpaged_pool", "pagefile", "peak_pagefile",
        )
    ]


def run(command, timeout):
    """Time the child and read its Windows peak working set after it exits."""
    read_memory = ctypes.WinDLL("Psapi", use_last_error=True).GetProcessMemoryInfo
    read_memory.argtypes = (win.HANDLE, ctypes.POINTER(ProcessMemory), win.DWORD)
    read_memory.restype = win.BOOL
    started = time.perf_counter()
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          encoding="utf-8", errors="replace") as child:
        try:
            stdout, stderr = child.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            child.kill()
            child.communicate()
            raise
        elapsed = time.perf_counter() - started
        memory = ProcessMemory()
        memory.size = ctypes.sizeof(memory)
        if not read_memory(int(child._handle), ctypes.byref(memory), memory.size):
            raise ctypes.WinError(ctypes.get_last_error())
        return {
            "command": [str(arg) for arg in command],
            "wall_seconds": elapsed,
            "peak_working_set_bytes": memory.peak_working_set,
            "exit_code": child.returncode,
            "stdout": stdout,
            "stderr": stderr,
        }


MODES = (
    ("plain", 0, (), ""),
    ("plain-drup", 0, ("--check-proofs", "--proof-prefix"), ".drup"),
    ("plain-lrup", 0, ("--check-proofs", "--lrup-prefix"), ".lrat"),
    ("cubes", 4, (), ""),
    ("cubes-joined-drup", 4, ("--check-joined-drup", "--proof-prefix"), ".drup"),
    ("cubes-worker-drup", 4, ("--check-proofs", "--proof-prefix"), ".drup"),
    ("cubes-lrup-online", 4, ("--cube-lrup",), ""),
    ("cubes-lrup-export", 4, ("--lrup-prefix",), ".cube-lrup"),
)


def solve(args, seed):
    modes = list(MODES)
    random.Random(seed).shuffle(modes)
    for name, workers, flags, suffix in modes:
        prefix = args.output / f"{name}-{seed}"
        command = [
            args.exe, "--n", "4", "--tt", "0x6996", "--start", "8", "--max", "8",
            "--cubes", str(workers), "--cube-depth", "2", "--seed", str(seed),
            "--proof-timing", *flags,
        ]
        if suffix:
            command.append(prefix)
        row = run(command, args.timeout)
        rows = [json.loads(line) for line in row["stdout"].splitlines()]
        if (row["exit_code"] != 0 or len(rows) != 2 or rows[0].get("status") != "UNSAT"
                or rows[1].get("final") != "UNSAT_WITHIN_RANGE"):
            raise RuntimeError(row)
        if (bool(suffix) or name == "cubes-lrup-online") and not rows[0].get("proof_checked"):
            raise RuntimeError(row)
        row.update(rows[0], mode=name, seed=seed)
        if suffix:
            row["proof_bytes"] = Path(f"{prefix}.k8{suffix}").stat().st_size
            if suffix != ".cube-lrup":
                row["cnf_bytes"] = Path(f"{prefix}.k8.cnf").stat().st_size
        yield row


def write_binary_lrat(source, destination):
    """Encode the native ASCII trace without trimming or changing any proof IDs."""
    with source.open("rb") as ascii_file, destination.open("xb") as binary_file:
        for line in ascii_file:
            tokens = line.split()
            if tokens[1] == b"d":
                encoded = bytearray(b"d")
                tokens = tokens[2:]
            else:
                encoded = bytearray(b"a")
            for token in tokens:
                value = int(token)
                unsigned = 2 * abs(value) + (value < 0)
                while unsigned >= 128:
                    encoded.append(128 | (unsigned & 127))
                    unsigned >>= 7
                encoded.append(unsigned)
            binary_file.write(encoded)


def check(args, seed):
    cnf = args.output / f"plain-lrup-{seed}.k8.cnf"
    ascii_proof = cnf.with_suffix(".lrat")
    binary_proof = args.output / f"plain-lrup-{seed}.k8.binary.lrat"
    if args.isa:
        started = time.perf_counter()
        write_binary_lrat(ascii_proof, binary_proof)
        yield {
            "mode": "binary-conversion", "seed": seed,
            "wall_seconds": time.perf_counter() - started,
            "proof_bytes": binary_proof.stat().st_size,
        }
    checks = []
    if args.trim:
        checks.append(("lrat-trim", [
            args.trim, "-S", "--no-trim", "--rup", cnf, ascii_proof,
        ], "s VERIFIED", 20, ascii_proof))
        if args.isa:
            checks.append(("lrat-trim-binary", [
                args.trim, "-S", "--no-trim", "--rup", cnf, binary_proof,
            ], "s VERIFIED", 20, binary_proof))
    if args.isa:
        checks.append(("lrat-isa", [args.isa, cnf, binary_proof],
                       "s VERIFIED UNSAT", 0, binary_proof))
    if args.cube_checker:
        package = args.output / f"cubes-lrup-export-{seed}.k8.cube-lrup"
        checks.append(("standalone-cube", [args.cube_checker, package], "", 0, package))
    for name, command, success, exit_code, proof in checks:
        row = run(command, args.timeout)
        if row["exit_code"] != exit_code or (success and success not in row["stdout"].splitlines()):
            raise RuntimeError(row)
        if name == "standalone-cube" and not json.loads(row["stdout"]).get("verified"):
            raise RuntimeError(row)
        yield dict(row, mode=name, seed=seed, proof_bytes=proof.stat().st_size)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--exe", type=Path, help="synsat_synth_cli executable")
    parser.add_argument("--trim", type=Path, help="LRAT-Trim executable")
    parser.add_argument("--isa", type=Path, help="LRAT-ISA executable")
    parser.add_argument("--cube-checker", type=Path, help="synsat_cube_check executable")
    parser.add_argument("--seeds", nargs="+", type=int, default=[1, 2, 3])
    parser.add_argument("--timeout", type=float, default=180)
    args = parser.parse_args()
    if not hasattr(ctypes, "WinDLL"):
        parser.error("Windows is required for the peak working set measurement")
    if not (args.exe or args.trim or args.isa or args.cube_checker):
        parser.error("provide at least one executable")
    args.output.mkdir(parents=True, exist_ok=True)
    if args.exe:
        measure(args, solve, "native.jsonl")
    if args.trim or args.isa or args.cube_checker:
        measure(args, check, "checkers.jsonl")


def measure(args, rows, filename):
    with (args.output / filename).open("x", encoding="utf-8") as journal:
        for seed in args.seeds:
            for row in rows(args, seed):
                print(json.dumps(row), file=journal, flush=True)
                print(f'{seed} {row["mode"]} {row["wall_seconds"]:.3f} s', flush=True)


if __name__ == "__main__":
    main()

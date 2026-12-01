"""Replay the native 16-target diagnostic with baseline and recursive construction."""

import argparse
import json
import random
import re
import subprocess
import time
from pathlib import Path


def invoke(command, timeout=60):
    start = time.perf_counter()
    result = subprocess.run(command, text=True, capture_output=True, timeout=timeout)
    return time.perf_counter() - start, result


def verify(record, n, truth, care):
    assert record["steps"] == len(record["gates"])
    for row in range(1 << n):
        if not ((care >> row) & 1):
            continue
        wires = [(row >> i) & 1 for i in range(n)]
        for op, a, b in record["gates"]:
            assert 0 <= a < b < len(wires) and op in (2, 4, 8, 14)
            wires.append((op >> (wires[a] + 2 * wires[b])) & 1)
        value = record.get("constant")
        if value is None:
            node, inverted = record["out"]
            assert 0 <= node < len(wires) and inverted in (0, 1)
            value = wires[node] ^ inverted
        assert value == (truth >> row) & 1


def spec(row):
    if "truth" in row:
        return row["n"], int(row["truth"], 16), int(row["care"], 16)
    path = row["certified_bound"]["result"][0]["math_certificate"]
    match = re.search(r"-n(\d+)-([0-9a-f]+)-([0-9a-f]+)\.math$", path)
    if not match or int(match[1]) != row["n"]:
        raise ValueError(f"diagnostic is missing its truth and care keys for {row['name']}")
    return int(match[1]), int(match[2], 16), int(match[3], 16)


def measure(args, row):
    n, truth, care = spec(row)
    common = [args.exe, "--n", str(n), "--tt", f"{truth:x}", "--care", f"{care:x}"]
    cert = args.output / f"{row['name']}.math"
    command = [*common, "--bound-only", "--math-certificate", cert, "--proof-timing"]
    if args.certified_enum4:
        command.append("--certified-enum4")
    seconds, generated = invoke(command)
    if generated.returncode:
        raise RuntimeError(generated.stderr)
    certificate = json.loads(generated.stdout)
    certified = certificate["lower_bound"]
    checked_seconds, checked = invoke([args.checker, cert])
    if checked.returncode:
        raise RuntimeError(checked.stderr)
    verdict = json.loads(checked.stdout)
    if (not verdict["verified"] or verdict["lower_bound"] != certified or verdict["n"] != n
            or int(verdict["care"], 16) != care or int(verdict["truth"], 16) != (truth & care)):
        raise RuntimeError(f"math checker disagreed on {row['name']}: {verdict}")
    reference = row.get("reference_gates")
    record = {"name": row["name"], "n": n, "family": row["family"], "truth": f"{truth:x}",
              "care": f"{care:x}", "reference_gates": reference,
              "certified_lower_bound": certified, "certificate_run_seconds": seconds,
              "certificate_generation_seconds": certificate["math_certificate_generation_seconds"],
              "certificate_in_process_check_seconds": certificate["math_certificate_verification_seconds"],
              "standalone_check_seconds": checked_seconds, "runs": []}
    for repeat in range(args.repeats):
        order = ("baseline", "recursive") if repeat % 2 == 0 else ("recursive", "baseline")
        for mode in order:
            command = [*common, "--construct-only", "--max", str(max(16, reference or 0)),
                       "--constructive-attempts", str(args.attempts)]
            if mode == "recursive":
                command.append("--recursive-constructive")
            wall, result = invoke(command)
            if result.returncode not in (0, 1):
                raise RuntimeError(result.stderr)
            witness = json.loads(result.stdout)
            if witness["final"] == "WITNESS" and result.returncode == 0:
                verify(witness, n, truth, care)
                if witness["steps"] < certified:
                    raise RuntimeError(f"witness contradicts certificate on {row['name']}")
            elif witness["final"] != "NO_WITNESS" or result.returncode != 1:
                raise RuntimeError(result.stdout)
            record["runs"].append({"mode": mode, "repeat": repeat, "wall_seconds": wall,
                                   "proved_minimum": witness.get("steps") == certified,
                                   "witness": witness})
    if args.first_gate_screen:
        budget = max(1, certified - 1)
        commands = [*common, "--start", str(budget), "--max", str(budget), "--seed", "1",
                    "--cubes", "0"]
        record["first_gate_screen"] = []
        for mode in ("unpruned", "conditioned"):
            command = [*commands, "--first-gate-bounds"] if mode == "conditioned" else commands
            try:
                wall, result = invoke(command, args.first_gate_screen)
            except subprocess.TimeoutExpired:
                record["first_gate_screen"].append(
                    {"mode": mode, "budget": budget, "status": "TIMEOUT"})
                continue
            if result.returncode:
                raise RuntimeError(result.stderr)
            rows = [json.loads(line) for line in result.stdout.splitlines()]
            verdict = rows[-1]
            if verdict["final"] == "SAT":
                verify(verdict, n, truth, care)
                if verdict["steps"] < certified:
                    raise RuntimeError(f"SAT contradicts certificate on {row['name']}")
            record["first_gate_screen"].append(
                {"mode": mode, "budget": budget, "status": verdict["final"],
                 "wall_seconds": wall, "records": rows})
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("diagnostic", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--attempts", type=int, default=50_000)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--certified-enum4", action="store_true",
                        help="measure the four-input certificate rule and its descendants")
    parser.add_argument("--held-out", type=int, default=0,
                        help="append this many random four-input complete/partial specifications")
    parser.add_argument("--first-gate-screen", type=float, default=0,
                        metavar="SECONDS", help="also compare isolated first-gate pruning at a fixed budget")
    args = parser.parse_args()
    if min(args.attempts, args.repeats) <= 0 or args.held_out < 0 or args.first_gate_screen < 0:
        parser.error("attempts and repeats must be positive and held-out count nonnegative")
    args.output.mkdir(parents=True, exist_ok=True)
    with args.diagnostic.open(encoding="utf-8-sig") as source, \
            (args.output / "runs.jsonl").open("x", encoding="utf-8") as output:
        cases = [json.loads(line) for line in source if line.strip()]
        rng = random.Random(417301)
        for i in range(args.held_out):
            truth = rng.getrandbits(16)
            care = rng.getrandbits(16) if i % 2 else 0xffff
            cases.append({"name": f"held-out-{i:02d}", "family": "random-partial" if i % 2 else "random-complete",
                          "n": 4, "truth": f"{truth:x}", "care": f"{care:x}"})
        for case in cases:
            row = measure(args, case)
            print(json.dumps(row), file=output, flush=True)
            print(row["name"], flush=True)


if __name__ == "__main__":
    main()

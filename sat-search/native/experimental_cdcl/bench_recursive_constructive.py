"""Replay the native 16-target diagnostic with baseline and recursive construction."""

import argparse
import json
import re
import subprocess
import time
from pathlib import Path


def invoke(command):
    start = time.perf_counter()
    result = subprocess.run(command, text=True, capture_output=True, timeout=60)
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
    path = row["certified_bound"]["result"][0]["math_certificate"]
    match = re.search(r"-n(\d+)-([0-9a-f]+)-([0-9a-f]+)\.math$", path)
    if not match or int(match[1]) != row["n"]:
        raise ValueError(f"diagnostic is missing its truth and care keys for {row['name']}")
    return int(match[1]), int(match[2], 16), int(match[3], 16)


def measure(args, row):
    n, truth, care = spec(row)
    common = [args.exe, "--n", str(n), "--tt", f"{truth:x}", "--care", f"{care:x}"]
    cert = args.output / f"{row['name']}.math"
    seconds, generated = invoke([*common, "--bound-only", "--math-certificate", cert])
    if generated.returncode:
        raise RuntimeError(generated.stderr)
    certified = json.loads(generated.stdout)["lower_bound"]
    checked_seconds, checked = invoke([args.checker, cert])
    if checked.returncode:
        raise RuntimeError(checked.stderr)
    verdict = json.loads(checked.stdout)
    if (not verdict["verified"] or verdict["lower_bound"] != certified or verdict["n"] != n
            or int(verdict["care"], 16) != care or int(verdict["truth"], 16) != (truth & care)):
        raise RuntimeError(f"math checker disagreed on {row['name']}: {verdict}")
    record = {"name": row["name"], "n": n, "family": row["family"], "truth": f"{truth:x}",
              "care": f"{care:x}", "reference_gates": row["reference_gates"],
              "certified_lower_bound": certified, "certificate_run_seconds": seconds,
              "standalone_check_seconds": checked_seconds, "runs": []}
    for repeat in range(args.repeats):
        order = ("baseline", "recursive") if repeat % 2 == 0 else ("recursive", "baseline")
        for mode in order:
            command = [*common, "--construct-only", "--max", str(max(16, row["reference_gates"])),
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
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("diagnostic", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--attempts", type=int, default=50_000)
    parser.add_argument("--repeats", type=int, default=3)
    args = parser.parse_args()
    if min(args.attempts, args.repeats) <= 0:
        parser.error("attempts and repeats must be positive")
    args.output.mkdir(parents=True, exist_ok=True)
    with args.diagnostic.open(encoding="utf-8-sig") as source, \
            (args.output / "runs.jsonl").open("x", encoding="utf-8") as output:
        for line in source:
            if line.strip():
                row = measure(args, json.loads(line))
                print(json.dumps(row), file=output, flush=True)
                print(row["name"], flush=True)


if __name__ == "__main__":
    main()

"""Proof-producing search and the monotone basis.

Build the CMake targets first, then run:
    python -B sat-search/native/experimental_cdcl/tests/test_proof_auto.py [--build DIR]

Checks:
  * every UNSAT budget from the cube split, the seed portfolio and --auto comes
    with a DRUP refutation accepted by both the native checker
    (synsat_drup_check) and the Python RUP checker in certify_synthesis.py;
  * a truncated proof is rejected;
  * proof mode refuses forced --symvar/--symgroup outside the symvar proof
    scope and --fence-topology;
  * --monotone reproduces published monotone minima (pequalnp note-1 edge
    functions, note-2 board functions), witnesses use only AND/OR without an
    output inverter, the free-NOT minimum never exceeds the monotone one, and a
    function with no monotone extension is refused.
"""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CDCL = HERE.parent
ROOT = CDCL.parents[2]
sys.path.insert(0, str(ROOT / "sat-search" / "experiments"))
sys.path.insert(0, str(ROOT / "sat-search" / "baselines"))

from certify_synthesis import check_proof  # noqa: E402
from run_baselines import verify as verify_aig  # noqa: E402

CALL_TIMEOUT = 240  # seconds per CLI call; every case below finishes far sooner


def run_cli(cli, *arguments, expect_error=False):
    run = subprocess.run([str(cli), *map(str, arguments)], capture_output=True, text=True,
                         timeout=CALL_TIMEOUT)
    if expect_error:
        if run.returncode == 0:
            raise AssertionError(f"expected a refusal: {arguments}")
        return run.stderr
    if run.returncode != 0:
        raise AssertionError(f"CLI failed {arguments}: {run.stderr}")
    return [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]


def read_dimacs(path):
    with path.open("r", encoding="ascii") as stream:
        header = stream.readline().split()
        assert header[:2] == ["p", "cnf"], path
        variables, expected = map(int, header[2:])
        clauses = [list(map(int, line.split()))[:-1] for line in stream if line.strip()]
    assert len(clauses) == expected, path
    return variables, clauses


def table(n, value, care=None):
    truth = care_mask = 0
    for row in range(1 << n):
        if care is None or care(row):
            care_mask |= 1 << row
            if value(row):
                truth |= 1 << row
    return truth, care_mask


def final_record(records):
    return next(record for record in records if "final" in record)


def minimum(records):
    final = final_record(records)
    return 0 if "constant" in final or not final.get("gates") else len(final["gates"])


def check_budget_proofs(drup_check, records, label):
    checked = 0
    for record in records:
        if record.get("status") != "UNSAT" or "proof_cnf" not in record:
            continue
        if not record.get("proof_checked"):
            raise AssertionError(f"{label}: UNSAT budget without an in-process check: {record}")
        cnf, drup = Path(record["proof_cnf"]), Path(record["proof_drup"])
        native = subprocess.run([str(drup_check), str(cnf), str(drup)], capture_output=True,
                                text=True, timeout=CALL_TIMEOUT)
        if native.returncode != 0:
            raise AssertionError(f"{label}: native checker rejected {drup}: {native.stdout}")
        variables, clauses = read_dimacs(cnf)
        with drup.open("r", encoding="ascii") as proof:
            check_proof(variables, clauses, proof)
        checked += 1
    return checked


def check_proof_modes(cli, drup_check, temp):
    # XOR3: every budget below the minimum must come with a checked
    # refutation, and all solve modes must agree on the minimum.
    n, (truth, care) = 3, table(3, lambda r: bin(r).count("1") % 2 == 1)
    answers = set()
    for label, extra in (("plain", []), ("cubes", ["--cubes", 4]),
                         ("portfolio", ["--portfolio", 3]), ("auto", ["--auto"])):
        prefix = temp / f"xor3-{label}"
        records = run_cli(cli, "--n", n, "--tt", hex(truth), "--care", hex(care), "--start", 1,
                          "--max", 9, "--check-proofs", "--proof-prefix", prefix, *extra)
        final = final_record(records)
        assert verify_aig(n, truth, care, final["gates"], final["out"]), (label, final)
        size = len(final["gates"])
        checked = check_budget_proofs(drup_check, records, label)
        if checked != size - 1:
            raise AssertionError(f"{label}: {checked} checked proofs for minimum {size}")
        answers.add(size)
    if len(answers) != 1:
        raise AssertionError(f"solve modes disagree on the XOR3 minimum: {answers}")

    # A 4-input function (minimum 7) large enough that the cube split splits.
    n, truth, care = 4, 0x17E8, 0xFFFF
    records = run_cli(cli, "--n", n, "--tt", hex(truth), "--care", hex(care), "--start", 1,
                      "--max", 12, "--cubes", 8, "--cube-depth", 2, "--check-proofs", "--proof-prefix",
                      temp / "f4-cubes")
    final = final_record(records)
    assert verify_aig(n, truth, care, final["gates"], final["out"]), final
    checked = check_budget_proofs(drup_check, records, "f4-cubes")
    assert checked == len(final["gates"]) - 1, (checked, final)

    # A truncated proof (only the empty clause) must fail for a budget whose
    # refutation needed lemmas.
    last = max((r for r in records if r.get("status") == "UNSAT"), key=lambda r: r["k"])
    tampered = temp / "tampered.drup"
    tampered.write_text("0\n", encoding="ascii")
    native = subprocess.run([str(drup_check), last["proof_cnf"], str(tampered)],
                            capture_output=True, text=True, timeout=CALL_TIMEOUT)
    if native.returncode == 0:
        raise AssertionError("native checker accepted a truncated proof")

    # Certified runs stay inside the proved scope: forcing the symmetry orders
    # next to an opt-in rule outside the symvar proof, or combining proofs with
    # topology fences, is refused; forcing symvar inside the scope is accepted.
    xor3 = ("--n", 3, "--tt", "0x96", "--start", 1, "--max", 7)
    for extra in (["--symvar", "--essential-input-coverage"],
                  ["--symgroup", "--operator-order", "percy"],
                  ["--symvar", "--signed-paths"], ["--fence-topology"]):
        run_cli(cli, *xor3, "--check-proofs", *extra, expect_error=True)
    assert minimum(run_cli(cli, *xor3, "--check-proofs", "--symvar", "--symgroup")) == 6
    assert minimum(run_cli(cli, *xor3, "--symvar", "--essential-input-coverage")) == 6
    return answers.pop()


def edge_function(vertices, edges):
    return table(vertices, lambda r: any((r >> u) & 1 and (r >> v) & 1 for u, v in edges))


def board(n, m, value):
    # Inputs: n row wires (bits 0..n-1) then m column wires. Cared points light
    # exactly one row and one column; value(u, v) is the board entry.
    def one_hot(bits):
        return bits != 0 and bits & (bits - 1) == 0

    def entry(row):
        rows, cols = row & ((1 << n) - 1), row >> n
        return value(rows.bit_length() - 1, cols.bit_length() - 1)

    return table(n + m, entry, lambda r: one_hot(r & ((1 << n) - 1)) and one_hot(r >> n))


def check_monotone(cli):
    path = lambda k: [(i, i + 1) for i in range(k - 1)]  # noqa: E731
    cycle = lambda k: path(k) + [(k - 1, 0)]  # noqa: E731
    # (label, n, tables, published monotone minimum, source)
    cases = [
        ("C4", 4, edge_function(4, cycle(4)), 3, "L-meta-112"),
        ("P4", 4, edge_function(4, path(4)), 4, "note-1 path n+floor(n/2)-2"),
        ("P5", 5, edge_function(5, path(5)), 5, "note-1 path"),
        ("P6", 6, edge_function(6, path(6)), 7, "note-1 path"),
        ("C5", 5, edge_function(5, cycle(5)), 7, "note-1 cycle n+ceil(n/2)-1"),
        ("boardA3x3", 6, board(3, 3, lambda u, v: not (u == v < 3)), 7, "note-2 Thm 4.6 n+m+1"),
        ("boardB3x3", 6, board(3, 3, lambda u, v: u == v < 3), 5, "note-2 board B"),
    ]
    rows = []
    for label, n, (truth, care), expected, source in cases:
        begin = time.perf_counter()
        records = run_cli(cli, "--n", n, "--tt", hex(truth), "--care", hex(care), "--start", 1,
                          "--max", expected + 1, "--monotone")
        seconds = time.perf_counter() - begin
        final = final_record(records)
        size = minimum(records)
        if size != expected:
            raise AssertionError(f"{label}: monotone minimum {size}, published {expected} ({source})")
        if final["out"][1] != 0 or any(op not in (8, 14) for op, _, _ in final["gates"]):
            raise AssertionError(f"{label}: witness leaves the AND/OR basis: {final}")
        assert verify_aig(n, truth, care, final["gates"], final["out"]), (label, final)
        free_not = minimum(run_cli(cli, "--n", n, "--tt", hex(truth), "--care", hex(care),
                                   "--start", 1, "--max", expected + 1))
        if free_not > size:
            raise AssertionError(f"{label}: free-NOT minimum {free_not} > monotone {size}")
        rows.append((label, size, free_not, round(seconds, 2)))

    # Every budget of a monotone run can be certified as well.
    truth, care = edge_function(5, path(5))
    with tempfile.TemporaryDirectory(prefix="synsat-mono-proof-") as temp:
        records = run_cli(cli, "--n", 5, "--tt", hex(truth), "--care", hex(care), "--start", 1,
                          "--max", 6, "--monotone", "--check-proofs")
        assert minimum(records) == 5
        assert sum(1 for r in records if r.get("proof_checked")) == 4, records

    # XOR has no monotone extension; constructive witnesses are outside the scope.
    xor, full = table(2, lambda r: r in (1, 2))
    error = run_cli(cli, "--n", 2, "--tt", hex(xor), "--care", hex(full), "--start", 1,
                    "--max", 4, "--monotone", expect_error=True)
    assert "monotone extension" in error, error
    error = run_cli(cli, "--n", 4, "--tt", hex(edge_function(4, path(4))[0]), "--start", 1,
                    "--max", 5, "--monotone", "--constructive", expect_error=True)
    assert "--monotone combines only" in error, error
    return rows


def main():
    build = CDCL / "build" / "Release"
    if len(sys.argv) == 3 and sys.argv[1] == "--build":
        build = Path(sys.argv[2])
    cli = build / "synsat_synth_cli.exe"
    drup_check = build / "synsat_drup_check.exe"
    for exe in (cli, drup_check):
        if not exe.exists():
            raise SystemExit(f"missing {exe}; build the CMake targets first")
    with tempfile.TemporaryDirectory(prefix="synsat-proof-auto-") as temp:
        xor3 = check_proof_modes(cli, drup_check, Path(temp))
    rows = check_monotone(cli)
    print(json.dumps({"ok": True, "xor3_minimum": xor3,
                      "monotone": [dict(zip(("case", "monotone", "free_not", "seconds"), r))
                                   for r in rows]}))


if __name__ == "__main__":
    main()

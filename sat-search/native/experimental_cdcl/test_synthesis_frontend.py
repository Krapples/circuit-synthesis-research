"""End-to-end checks for the C++ SSV/CEGAR exact-AIG frontend.

Build the CLI first, then run:
    python -B sat-search/native/experimental_cdcl/test_synthesis_frontend.py
"""

import json
from math import comb
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "sat-search" / "experiments"))
sys.path.insert(0, str(ROOT / "sat-search" / "baselines"))

from certify_synthesis import check_proof
from run_baselines import verify as verify_aig


def run_cli(cli, *arguments):
    run = subprocess.run(
        [str(cli), *arguments], check=True, capture_output=True, text=True
    )
    return [json.loads(line) for line in run.stdout.splitlines()]


def read_dimacs(path):
    with path.open("r", encoding="ascii") as stream:
        header = stream.readline().split()
        if len(header) != 4 or header[:2] != ["p", "cnf"]:
            raise AssertionError(f"invalid DIMACS header in {path}")
        variables, expected_clauses = map(int, header[2:])
        clauses = []
        for line in stream:
            values = list(map(int, line.split()))
            if not values or values[-1] != 0:
                raise AssertionError(f"invalid DIMACS clause in {path}")
            clauses.append(values[:-1])
    if len(clauses) != expected_clauses:
        raise AssertionError(f"wrong clause count in {path}")
    return variables, clauses


def check_witness(n, truth, care, final):
    if "constant" in final:
        expected = final["constant"]
        for row in range(1 << n):
            if (care >> row) & 1 and ((truth >> row) & 1) != expected:
                raise AssertionError(f"wrong constant witness: {final}")
        return
    if not verify_aig(n, truth, care, final["gates"], final["out"]):
        raise AssertionError(f"independent AIG witness check failed: {final}")


def check_prefix_colex(cli, temp):
    # Majority has minimum four. Fix every row so formula size differences
    # measure only the two alternative colex encodings.
    args = ("--n", "3", "--tt", "0xe8", "--start", "2", "--max", "4", "--no-cegar")
    direct = run_cli(cli, *args)
    compact = run_cli(cli, *args, "--prefix-colex", "--proof-prefix", str(temp / "colex"))
    if direct[-1].get("steps") != 4 or compact[-1].get("steps") != 4:
        raise AssertionError(f"wrong majority minimum: {direct[-1]}, {compact[-1]}")
    check_witness(3, 0xe8, 0xff, compact[-1])
    for old, new in zip(direct[:-1], compact[:-1], strict=True):
        if any(old[key] != new[key] for key in ("k", "status", "variables", "rows")):
            raise AssertionError(f"colex encodings disagree: {old}, {new}")
        # With m pairs the order clauses shrink from C(m, 2) to m - 1.
        saved = sum(comb(comb(3 + gate, 2) - 1, 2) for gate in range(new["k"] - 1))
        if old["clauses"] - new["clauses"] != saved:
            raise AssertionError(f"wrong colex clause savings: {old}, {new}, expected {saved}")
        if new["status"] == "UNSAT":
            variables, clauses = read_dimacs(Path(new["proof_cnf"]))
            with Path(new["proof_drup"]).open("r", encoding="ascii") as proof:
                check_proof(variables, clauses, proof)

    # On the x2=0 slice this partial function is two-input XOR.
    partial = run_cli(cli, "--n", "3", "--tt", "0x96", "--care", "0x0f", "--start", "1",
                      "--max", "3", "--cegar-order", "first", "--truth-table-ops",
                      "--prefix-colex")
    if partial[-1].get("steps") != 3:
        raise AssertionError(f"wrong partial XOR minimum with prefix colex: {partial}")
    check_witness(3, 0x96, 0x0f, partial[-1])


def main():
    cli = HERE / "build" / "Release" / "synsat_synth_cli.exe"
    if len(sys.argv) == 3 and sys.argv[1] == "--cli":
        cli = Path(sys.argv[2])
    if not cli.exists():
        raise SystemExit(f"missing C++ frontend: {cli}; build the CMake target first")

    with tempfile.TemporaryDirectory(prefix="synsat-ssv-cegar-") as temp:
        check_prefix_colex(cli, Path(temp))
        proof_prefix = Path(temp) / "xor"
        records = run_cli(
            cli,
            "--n", "2",
            "--tt", "0x6",
            "--start", "1",
            "--max", "3",
            "--initial-rows", "1",
            "--proof-prefix", str(proof_prefix),
        )
        budgets = [record for record in records if "k" in record]
        final = next(record for record in records if "final" in record)

        if [(record["k"], record["status"]) for record in budgets] != [
            (1, "UNSAT"), (2, "UNSAT"), (3, "SAT")
        ]:
            raise AssertionError(f"wrong minimum-search verdicts: {budgets}")
        if budgets[0]["rows"] <= 1:
            raise AssertionError("the first budget did not add counterexample rows")
        if final["steps"] != 3:
            raise AssertionError(f"two-input XOR should require 3 AIG nodes: {final}")
        check_witness(2, 0x6, 0xF, final)

        luby_records = run_cli(
            cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
            "--restart", "luby",
        )
        luby_final = next(record for record in luby_records if "final" in record)
        if luby_final.get("steps") != 3:
            raise AssertionError(f"Luby restart policy changed the XOR minimum: {luby_records}")
        check_witness(2, 0x6, 0xF, luby_final)

        empty_range = subprocess.run(
            [str(cli), "--n", "2", "--tt", "0x6", "--start", "4", "--max", "3"],
            check=False, capture_output=True, text=True,
        )
        empty_records = [json.loads(line) for line in empty_range.stdout.splitlines()]
        empty_final = next((record for record in empty_records if "final" in record), None)
        if empty_range.returncode == 0 or not empty_final or empty_final["final"] != "UNKNOWN":
            raise AssertionError(f"empty budget range was mislabeled: {empty_range.stdout}")

        checked_steps = {}
        for record in budgets:
            if record["status"] != "UNSAT":
                continue
            variables, clauses = read_dimacs(Path(record["proof_cnf"]))
            proof_path = Path(record["proof_drup"])
            with proof_path.open("r", encoding="ascii") as proof:
                checked_steps[record["k"]] = check_proof(variables, clauses, proof)
        if set(checked_steps) != {1, 2}:
            raise AssertionError(f"missing checked below-minimum proofs: {checked_steps}")

        # Hold all four rows fixed when comparing the two encodings.
        truth_table_proof_prefix = Path(temp) / "xor-truth-table"
        xor_arguments = ("--n", "2", "--tt", "0x6", "--start", "1", "--max", "3")
        fixed_rows = run_cli(cli, *xor_arguments, "--no-cegar")
        truth_table_rows = run_cli(
            cli, *xor_arguments, "--no-cegar", "--truth-table-ops",
            "--proof-prefix", str(truth_table_proof_prefix),
        )
        if truth_table_rows[-1].get("steps") != 3:
            raise AssertionError(f"truth-table operators changed XOR minimum: {truth_table_rows}")
        check_witness(2, 0x6, 0xF, truth_table_rows[-1])
        for one_hot, truth_table in zip(fixed_rows[:-1], truth_table_rows[:-1], strict=True):
            if (truth_table["k"], truth_table["status"], truth_table["rows"]) != (
                one_hot["k"], one_hot["status"], one_hot["rows"]
            ):
                raise AssertionError(f"operator encodings disagree: {one_hot}, {truth_table}")
            if one_hot["variables"] - truth_table["variables"] != 4 * one_hot["k"]:
                raise AssertionError(f"unexpected operator variable count: {truth_table}")
            if truth_table["clauses"] >= one_hot["clauses"]:
                raise AssertionError(f"truth-table operators did not shorten CNF: {truth_table}")
            if truth_table["status"] == "UNSAT":
                variables, clauses = read_dimacs(Path(truth_table["proof_cnf"]))
                with Path(truth_table["proof_drup"]).open("r", encoding="ascii") as proof:
                    check_proof(variables, clauses, proof)

        # All 16 two-input functions have known exact AIG minima: constants and
        # literals cost zero, XOR/XNOR cost three, and the eight AND-type gates
        # cost one. This exhausts the complete two-input truth-table space.
        zero_gate = {0x0, 0xF, 0x3, 0x5, 0xA, 0xC}
        parity = {0x6, 0x9}
        minima = {}
        for truth in range(16):
            expected = 0 if truth in zero_gate else 3 if truth in parity else 1
            for operator_options in ((), ("--truth-table-ops",)):
                run = run_cli(
                    cli, "--n", "2", "--tt", hex(truth), "--start", "1",
                    "--max", "3", "--initial-rows", "1", *operator_options,
                )
                result = next(record for record in run if "final" in record)
                if result.get("steps") != expected:
                    raise AssertionError(
                        f"truth table 0x{truth:x} {operator_options}: "
                        f"expected {expected}, got {result}"
                    )
                check_witness(2, truth, 0xF, result)
            minima[f"0x{truth:x}"] = expected

        # Exercise partial care semantics and row refinement on a one-gate
        # witness. The care rows are assignments 1, 2, and 3.
        partial = run_cli(
            cli, "--n", "2", "--tt", "0x6", "--care", "0xE",
            "--start", "1", "--max", "1", "--initial-rows", "1",
        )

        partial_final = next(record for record in partial if "final" in record)
        if partial_final.get("steps") != 1:
            raise AssertionError(f"partial CEGAR case failed: {partial}")
        check_witness(2, 0x6, 0xE, partial_final)
        partial_truth_table = run_cli(
            cli, "--n", "2", "--tt", "0x6", "--care", "0xE", "--start", "1",
            "--max", "1", "--cegar-order", "first", "--truth-table-ops",
        )
        if partial_truth_table[-1].get("steps") != 1:
            raise AssertionError(f"partial truth-table operator case failed: {partial_truth_table}")
        check_witness(2, 0x6, 0xE, partial_truth_table[-1])

        three_input = {}
        for truth, maximum, expected in ((0x96, 6, 6), (0xE8, 4, 4), (0x80, 2, 2)):
            run = run_cli(
                cli, "--n", "3", "--tt", hex(truth), "--start", "2",
                "--max", str(maximum), "--initial-rows", "2",
            )
            result = next(record for record in run if "final" in record)
            if result.get("steps") != expected:
                raise AssertionError(
                    f"3-input truth table 0x{truth:x}: expected {expected}, got {result}"
                )
            check_witness(3, truth, 0xFF, result)
            three_input[f"0x{truth:x}"] = expected

        full = run_cli(
            cli, "--n", "2", "--tt", "0x6", "--start", "1",
            "--max", "3", "--initial-rows", "1", "--full-noreapply",
        )
        full_final = next(record for record in full if "final" in record)
        if full_final.get("steps") != 3:
            raise AssertionError(f"full minimum-preserving no-reapplication changed XOR minimum: {full}")
        check_witness(2, 0x6, 0xF, full_final)

        print(json.dumps({
            "result": "PASS",
            "minimum_xor": final["steps"],
            "cegar_rows_at_k1": budgets[0]["rows"],
            "rup_steps_by_budget": checked_steps,
            "exhaustive_two_input_minima": minima,
            "known_three_input_minima": three_input,
            "partial_care_checked": True,
            "full_no_reapplication_checked": True,
            "luby_restart_checked": True,
            "empty_range_reports_unknown": True,
            "truth_table_operators_checked": True,
            "prefix_colex_checked": True,
        }, sort_keys=True))


if __name__ == "__main__":
    main()

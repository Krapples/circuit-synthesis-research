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

    # Exercise the opt-in watcher blocker through the synthesis API and check
    # its below-minimum DRUP proof plus returned minimum-size witness.
    blocker_prefix = temp / "xor-blockers"
    blocked = run_cli(
        cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
        "--truth-table-ops", "--prefix-colex", "--blocking-literals",
        "--proof-prefix", str(blocker_prefix),
    )
    if [(record["k"], record["status"]) for record in blocked if "k" in record] != [
        (1, "UNSAT"), (2, "UNSAT"), (3, "SAT")
    ]:
        raise AssertionError(f"watcher blockers changed XOR search result: {blocked}")
    check_witness(2, 0x6, 0xF, next(record for record in blocked if "final" in record))
    for record in blocked:
        if record.get("status") == "UNSAT":
            variables, clauses = read_dimacs(Path(record["proof_cnf"]))
            with Path(record["proof_drup"]).open("r", encoding="ascii") as proof:
                check_proof(variables, clauses, proof)


def check_fence_topology(cli, temp):
    # Two-input XOR needs two parallel first-level gates followed by a root.
    # The fence search must prove smaller budgets across every shape and return
    # a witness from the first satisfiable shape.
    proof_prefix = temp / "fenced-xor"
    records = run_cli(
        cli,
        "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
        "--fence-topology", "--proof-prefix", str(proof_prefix),
    )
    fence_runs = [record for record in records if "fence" in record and "k" in record]
    summaries = [record for record in records if record.get("budget_summary")]
    final = next(record for record in records if "final" in record)
    if [(record["k"], record["status"]) for record in fence_runs] != [
        (1, "UNSAT"), (2, "UNSAT"), (3, "SAT")
    ]:
        raise AssertionError(f"wrong fenced XOR verdicts: {fence_runs}")
    if [(record["k"], record["status"]) for record in summaries] != [
        (1, "UNSAT"), (2, "UNSAT"), (3, "SAT")
    ]:
        raise AssertionError(f"wrong fenced budget summaries: {summaries}")
    if final.get("steps") != 3 or final.get("fence") != [2, 1]:
        raise AssertionError(f"wrong fenced XOR minimum/topology: {final}")
    check_witness(2, 0x6, 0xF, final)

    checked = set()
    for record in fence_runs:
        if record["status"] != "UNSAT":
            continue
        variables, clauses = read_dimacs(Path(record["proof_cnf"]))
        with Path(record["proof_drup"]).open("r", encoding="ascii") as proof:
            check_proof(variables, clauses, proof)
        checked.add(record["k"])
    if checked != {1, 2}:
        raise AssertionError(f"missing independently checked fenced proofs: {checked}")

    parallel = run_cli(
        cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
        "--fence-topology", "--fence-workers", "4",
    )
    parallel_final = next(record for record in parallel if "final" in record)
    parallel_summary = [record for record in parallel if record.get("budget_summary")]
    if parallel_final.get("steps") != 3:
        raise AssertionError(f"parallel fence search changed XOR minimum: {parallel}")
    if any(record["workers"] < 1 for record in parallel_summary):
        raise AssertionError(f"parallel fence worker count was not reported: {parallel_summary}")
    check_witness(2, 0x6, 0xF, parallel_final)

    # Three-input majority is minimum four. All size-three fences are
    # impossible; the first feasible size-four fence gives a witness.
    majority_proof_prefix = temp / "majority-fences"
    majority = run_cli(
        cli, "--n", "3", "--tt", "0xe8", "--start", "3", "--max", "4",
        "--no-cegar", "--truth-table-ops", "--prefix-colex", "--fence-topology",
        "--filter-fences", "--proof-prefix", str(majority_proof_prefix),
    )
    majority_fences = [record for record in majority if "fence" in record and "k" in record]
    majority_summary = next(record for record in majority if record.get("budget_summary"))
    majority_final = next(record for record in majority if "final" in record)
    if [(record["fence"], record["status"]) for record in majority_fences] != [
        ([2, 1], "UNSAT"), ([1, 1, 1], "UNSAT"), ([2, 1, 1], "SAT")
    ]:
        raise AssertionError(f"fence enumeration did not continue to majority witness: {majority}")
    majority_summaries = [record for record in majority if record.get("budget_summary")]
    if [(record["k"], record["status"], record["fences_attempted"])
        for record in majority_summaries] != [(3, "UNSAT", 2), (4, "SAT", 1)]:
        raise AssertionError(f"wrong majority fence aggregate: {majority_summary}, {majority_final}")
    if majority_final.get("steps") != 4:
        raise AssertionError(f"wrong majority fence minimum: {majority_final}")
    check_witness(3, 0xe8, 0xFF, majority_final)
    majority_proofs = set()
    for record in majority_fences:
        if record["status"] != "UNSAT":
            continue
        proof_cnf = Path(record["proof_cnf"])
        proof_drup = Path(record["proof_drup"])
        if proof_cnf in majority_proofs or not proof_cnf.exists() or not proof_drup.exists():
            raise AssertionError(f"fence proof output was missing or overwritten: {record}")
        variables, clauses = read_dimacs(proof_cnf)
        with proof_drup.open("r", encoding="ascii") as proof:
            check_proof(variables, clauses, proof)
        majority_proofs.add(proof_cnf)
    if len(majority_proofs) != 2:
        raise AssertionError(f"expected one checked proof for each UNSAT fence: {majority_proofs}")

    # A minimum three-input parity circuit has six gates. At budget four,
    # [3, 1] is impossible: all three penultimate-level gates would have to
    # feed the single two-input root. The opt-in filter drops only that fence.
    parity_proof_prefix = temp / "parity-fences"
    parity = run_cli(
        cli, "--n", "3", "--tt", "0x96", "--start", "3", "--max", "4",
        "--no-cegar", "--truth-table-ops", "--prefix-colex", "--fence-topology",
        "--filter-fences",
        "--proof-prefix", str(parity_proof_prefix),
    )
    parity_fences = [record for record in parity if "fence" in record and "k" in record]
    parity_summaries = [record for record in parity if record.get("budget_summary")]
    if [(record["k"], record["status"], record["fence"]) for record in parity_fences] != [
        (3, "UNSAT", [2, 1]), (3, "UNSAT", [1, 1, 1]),
        (4, "UNSAT", [2, 1, 1]), (4, "UNSAT", [1, 2, 1]),
        (4, "UNSAT", [1, 1, 1, 1]),
    ]:
        raise AssertionError(f"fence filter omitted a feasible shape or retained an impossible one: {parity_fences}")
    if [(record["k"], record["status"], record["fences_attempted"])
        for record in parity_summaries] != [(3, "UNSAT", 2), (4, "UNSAT", 3)]:
        raise AssertionError(f"wrong filtered-fence counts: {parity_summaries}")
    for record in parity_fences:
        variables, clauses = read_dimacs(Path(record["proof_cnf"]))
        with Path(record["proof_drup"]).open("r", encoding="ascii") as proof:
            check_proof(variables, clauses, proof)

    parity_unfiltered = run_cli(
        cli, "--n", "3", "--tt", "0x96", "--start", "3", "--max", "4",
        "--no-cegar", "--truth-table-ops", "--prefix-colex", "--fence-topology",
    )
    unfiltered_fences = [record for record in parity_unfiltered if "fence" in record and "k" in record]
    unfiltered_summaries = [record for record in parity_unfiltered if record.get("budget_summary")]
    if [(record["k"], record["status"], record["fence"]) for record in unfiltered_fences] != [
        (3, "UNSAT", [2, 1]), (3, "UNSAT", [1, 1, 1]),
        (4, "UNSAT", [3, 1]), (4, "UNSAT", [2, 1, 1]),
        (4, "UNSAT", [1, 2, 1]), (4, "UNSAT", [1, 1, 1, 1]),
    ]:
        raise AssertionError(f"default unfiltered fences changed: {unfiltered_fences}")
    if [(record["k"], record["fences_attempted"]) for record in unfiltered_summaries] != [
        (3, 2), (4, 4)
    ]:
        raise AssertionError(f"wrong default unfiltered-fence counts: {unfiltered_summaries}")


def check_mathematical_pruning(cli):
    zero_gate = {0x0, 0xF, 0x3, 0x5, 0xA, 0xC}
    parity = {0x6, 0x9}
    modes = (
        ("output canalization", ("--prune-output-canalization",)),
        ("single input reader caps", ("--cofactor-reader-caps", "--reader-subsets", "1")),
        ("paired input reader caps", ("--cofactor-reader-caps", "--reader-subsets", "2")),
        ("all-input restriction caps", ("--cofactor-reader-caps", "--reader-subsets", "3")),
        ("essential input coverage", ("--essential-input-coverage",)),
        ("signed paths", ("--signed-paths",)),
        ("combined restrictions", ("--prune-output-canalization", "--cofactor-reader-caps",
                                    "--reader-subsets", "2")),
    )
    for label, arguments in modes:
        for truth in range(16):
            expected = 0 if truth in zero_gate else 3 if truth in parity else 1
            run = run_cli(cli, "--n", "2", "--tt", hex(truth), "--start", "1",
                          "--max", "3", "--truth-table-ops", *arguments)
            result = next(record for record in run if "final" in record)
            if result.get("steps") != expected:
                raise AssertionError(f"{label} changed minimum for 0x{truth:x}: {result}")
            check_witness(2, truth, 0xF, result)

    # Compare partial-care searches against the unpruned native reference.
    for truth, care in ((0x96, 0x0F), (0x69, 0x3F), (0xA5, 0x5A)):
        baseline = run_cli(cli, "--n", "3", "--tt", hex(truth), "--care", hex(care),
                           "--start", "1", "--max", "3")
        expected = next(record for record in baseline if "final" in record).get("steps")
        for _, arguments in modes:
            run = run_cli(cli, "--n", "3", "--tt", hex(truth), "--care", hex(care),
                          "--start", "1", "--max", "3", *arguments)
            result = next(record for record in run if "final" in record)
            if result.get("steps") != expected:
                raise AssertionError(
                    f"partial-care pruning changed 0x{truth:x}/0x{care:x}: {result} vs {expected}"
                )
            if result.get("steps") is not None:
                check_witness(3, truth, care, result)

    # Exhaust the complete two-input function space against known minima.
    zero_gate = {0x0, 0xF, 0x3, 0x5, 0xA, 0xC}
    parity = {0x6, 0x9}
    for truth in range(16):
        expected = 0 if truth in zero_gate else 3 if truth in parity else 1
        run = run_cli(
            cli, "--n", "2", "--tt", hex(truth), "--start", "1", "--max", "3",
            "--fence-topology", "--truth-table-ops", "--prefix-colex",
        )
        result = next(record for record in run if "final" in record)
        if result.get("steps") != expected:
            raise AssertionError(
                f"fenced truth table 0x{truth:x}: expected {expected}, got {result}"
            )
        check_witness(2, truth, 0xF, result)

    # Recursive residual cofactor bounds plus the reader-frontier inequality
    # preserve every complete two-input minimum and its independently checked
    # witness.
    for truth in range(16):
        expected = 0 if truth in zero_gate else 3 if truth in parity else 1
        run = run_cli(
            cli, "--n", "2", "--tt", hex(truth), "--start", "1", "--max", "3",
            "--residual-frontier",
        )
        result = next(record for record in run if "final" in record)
        if result.get("steps") != expected:
            raise AssertionError(f"residual frontier changed 0x{truth:x}: {result}")
        check_witness(2, truth, 0xF, result)

    # Each operator-specific adjacent absorption rule is independently
    # optional. Exhaust the 2-input truth tables under each setting.
    for rule in ("--no-basic-and-absorption", "--no-basic-or-absorption",
                 "--no-basic-noreapply"):
        for truth in range(16):
            expected = 0 if truth in zero_gate else 3 if truth in parity else 1
            run = run_cli(
                cli, "--n", "2", "--tt", hex(truth), "--start", "1", "--max", "3", rule,
            )
            result = next(record for record in run if "final" in record)
            if result.get("steps") != expected:
                raise AssertionError(f"{rule} changed 0x{truth:x}: {result}")
            check_witness(2, truth, 0xF, result)

    # Alternative exactly-one encodings must preserve the complete 2-input
    # minimum table, and batch refinement must preserve the XOR witness.
    for cardinality in ("pairwise", "hybrid"):
        for truth in range(16):
            expected = 0 if truth in zero_gate else 3 if truth in parity else 1
            run = run_cli(cli, "--n", "2", "--tt", hex(truth), "--start", "1",
                          "--max", "3", "--truth-table-ops", "--cardinality", cardinality)
            result = next(record for record in run if "final" in record)
            if result.get("steps") != expected:
                raise AssertionError(f"{cardinality} truth table 0x{truth:x}: {result}")
            check_witness(2, truth, 0xF, result)
    for truth in range(16):
        expected = 0 if truth in zero_gate else 3 if truth in parity else 1
        run = run_cli(cli, "--n", "2", "--tt", hex(truth), "--start", "1",
                      "--max", "3", "--truth-table-ops", "--factored-mux")
        result = next(record for record in run if "final" in record)
        if result.get("steps") != expected:
            raise AssertionError(f"factored mux truth table 0x{truth:x}: {result}")
        check_witness(2, truth, 0xF, result)
    for refinement in ("batch", "all", "adaptive"):
        run = run_cli(cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
                      "--cegar-refine", refinement, "--cegar-batch", "3")
        result = next(record for record in run if "final" in record)
        if result.get("steps") != 3:
            raise AssertionError(f"{refinement} CEGAR failed on XOR2: {result}")
        check_witness(2, 0x6, 0xF, result)


def main():
    cli = HERE / "build" / "Release" / "synsat_synth_cli.exe"
    if len(sys.argv) == 3 and sys.argv[1] == "--cli":
        cli = Path(sys.argv[2])
    if not cli.exists():
        raise SystemExit(f"missing C++ frontend: {cli}; build the CMake target first")

    with tempfile.TemporaryDirectory(prefix="synsat-ssv-cegar-") as temp:
        check_prefix_colex(cli, Path(temp))
        check_fence_topology(cli, Path(temp))
        check_mathematical_pruning(cli)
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

        simulation_modes = {}
        for mode in ("--preallocate-simulation-vars", "--dynamic-simulation-vars"):
            simulated = run_cli(
                cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
                "--initial-rows", "1", mode,
            )
            simulated_final = next(record for record in simulated if "final" in record)
            if simulated_final.get("steps") != 3:
                raise AssertionError(f"{mode} changed XOR minimum: {simulated}")
            check_witness(2, 0x6, 0xF, simulated_final)
            simulation_modes[mode] = simulated_final
        if simulation_modes["--preallocate-simulation-vars"].get("cegar_rows") != \
                simulation_modes["--dynamic-simulation-vars"].get("cegar_rows"):
            raise AssertionError(f"simulation allocation changed the CEGAR row history: {simulation_modes}")

        replay_prefix = Path(temp) / "xor-cegar-replay"
        replay = run_cli(
            cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "1",
            "--initial-rows", "1", "--cegar-replay", "1,2,3",
            "--trace-cnf", str(replay_prefix),
        )
        replay_budget = next(record for record in replay if "k" in record)
        if replay_budget.get("cegar_rows") != [1, 2, 3]:
            raise AssertionError(f"explicit CEGAR sequence was not replayed: {replay_budget}")
        trace_stem = Path(replay_budget["cnf_trace_prefix"])
        trace_paths = [Path(str(trace_stem) + ".round0000.cnf")]
        trace_paths.extend(path for path in sorted(
            trace_stem.parent.glob(trace_stem.name + ".round*.cnf")
        ) if path.name != trace_stem.name + ".round0000.cnf")
        if len(trace_paths) != 4:
            raise AssertionError(f"expected baseline plus three CEGAR snapshots: {trace_paths}")
        for path in trace_paths:
            read_dimacs(path)

        replay_proof_prefix = Path(temp) / "xor-short-first"
        reordered = run_cli(
            cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "1",
            "--no-cegar", "--clause-order", "short-first",
            "--proof-prefix", str(replay_proof_prefix),
        )
        reordered_unsat = next(record for record in reordered if record.get("status") == "UNSAT")
        variables, clauses = read_dimacs(Path(reordered_unsat["proof_cnf"]))
        with Path(reordered_unsat["proof_drup"]).open("r", encoding="ascii") as proof:
            check_proof(variables, clauses, proof)

        for ordering in ("native", "percy"):
            ordered = run_cli(
                cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
                "--no-cegar", "--truth-table-ops", "--operator-order", ordering,
            )
            ordered_final = next(record for record in ordered if "final" in record)
            if ordered_final.get("steps") != 3:
                raise AssertionError(f"{ordering} operator order changed XOR minimum: {ordered}")
            check_witness(2, 0x6, 0xF, ordered_final)

        for cardinality in ("sequential", "native"):
            native_run = run_cli(
                cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
                "--initial-rows", "1", "--cardinality", cardinality,
            )
            native_final = next(record for record in native_run if "final" in record)
            if native_final.get("steps") != 3:
                raise AssertionError(f"{cardinality} cardinality changed XOR minimum: {native_run}")
            check_witness(2, 0x6, 0xF, native_final)

        for phase in ("positive", "negative"):
            phased = run_cli(
                cli, "--n", "2", "--tt", "0x6", "--start", "1", "--max", "3",
                "--no-cegar", "--initial-polarity", phase,
                "--initial-variable-order", "role",
                "--no-basic-and-absorption", "--no-colex-fanins",
            )
            phased_final = next(record for record in phased if "final" in record)
            if phased_final.get("steps") != 3:
                raise AssertionError(f"independent structural settings changed XOR minimum: {phased}")
            check_witness(2, 0x6, 0xF, phased_final)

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
            "explicit_cegar_replay_and_cnf_trace_checked": True,
            "percy_operator_order_checked": True,
            "clause_order_proof_checked": True,
            "native_cardinality_checked": True,
            "residual_frontier_exhaustive_two_input_checked": True,
            "operator_absorption_toggles_exhaustive_two_input_checked": True,
            "preallocated_and_dynamic_simulation_variables_checked": True,
            "initial_branching_and_independent_constraints_checked": True,
        }, sort_keys=True))


if __name__ == "__main__":
    main()

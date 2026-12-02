"""Small differential and certificate checks for the experimental SynSat backend.

Run from the repository root with:
    python -B synsat/tests/test_synsat.py
"""

from itertools import combinations, product
import os
from pathlib import Path
import random
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SAT = ROOT / "sat-search"
SYNSAT = ROOT / "synsat"
sys.path.insert(0, str(ROOT / ".scratch-sat"))
sys.path.insert(0, str(SAT / "verify"))
sys.path.insert(0, str(SAT / "experiments"))
sys.path.insert(0, str(SAT / "theory"))
sys.path.insert(0, str(SYNSAT / "experiments"))
sys.path.insert(0, str(SYNSAT / "bindings"))
os.environ["CUBE_SEARCH_STOP_FILE"] = str(Path(tempfile.gettempdir()) / f"synsat-stop-{os.getpid()}")

from synsat_adapter import SynSatSolver
from sat_encoding_bound_review import satisfiable as brute_cnf
from certify_synthesis import check_proof
from bench_aig_npn4 import aig_witness, build_cnf
from phase_budget_cnf import reference as aig_function_oracle
from run_baselines import verify as verify_aig
import reference as ref
import cube_search

_ACTIVE_POOL = [None]
_ORIGINAL_IDPOOL = ref.IDPool


def _capture_reference_pool(*args, **kwargs):
    pool = _ORIGINAL_IDPOOL(*args, **kwargs)
    _ACTIVE_POOL[0] = pool
    return pool


class _ReferenceSynSat:
    """Adapt SynSat to the independent reference encoder's PySAT-shaped call site."""

    def __init__(self, name=None, bootstrap_with=(), with_proof=False):
        del name
        self.solver = SynSatSolver(bootstrap_with=bootstrap_with, pool=_ACTIVE_POOL[0], n_inputs=4)
        if with_proof:
            self.solver.set_proof_enabled(True)

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.solver.delete()
        return False

    def solve(self):
        return self.solver.solve()

    def solve_limited(self, expect_interrupt=False):
        return self.solver.solve_limited(expect_interrupt=expect_interrupt)

    def interrupt(self):
        self.solver.interrupt()

    def get_model(self):
        return self.solver.get_model()

    def get_proof(self):
        return self.solver.get_proof()


class _StressScopePool:
    """Small pool supplying every circuit-variable role understood by the adapter."""
    top = 5
    _objects = {1: (5, "and"), 2: (5, 0, 1), 3: (5, 0, 0),
                4: ("val", 0, 5), 5: ("arg", 1, 5, 0)}

    def obj(self, variable):
        return self._objects.get(variable)


def oracle(clauses):
    """Use the repository's independent exhaustive CNF evaluator."""
    return brute_cnf([[(abs(lit), lit > 0) for lit in clause] for clause in clauses])


def cnf_clauses(nvars):
    """Every nonempty, non-tautological clause over nvars, each variable used at most once."""
    out = []
    for signs in product((0, 1, -1), repeat=nvars):
        clause = tuple((i + 1) * sign for i, sign in enumerate(signs) if sign)
        if clause:
            out.append(clause)
    return sorted(out, key=lambda c: (len(c), c))


def max_variable(clauses, assumptions=()):
    values = [abs(lit) for clause in clauses for lit in clause]
    values.extend(abs(lit) for lit in assumptions)
    return max(values, default=0)


def pigeonhole_cnf(pigeons, holes):
    """Standard pairwise CNF saying pigeons inject into fewer holes."""
    var = lambda p, h: p * holes + h + 1
    clauses = [[var(p, h) for h in range(holes)] for p in range(pigeons)]
    for p in range(pigeons):
        clauses.extend([[-var(p, h1), -var(p, h2)]
                        for h1, h2 in combinations(range(holes), 2)])
    for h in range(holes):
        clauses.extend([[-var(p1, h), -var(p2, h)]
                        for p1, p2 in combinations(range(pigeons), 2)])
    return clauses


class SynSatDifferential(unittest.TestCase):
    def assert_model_satisfies(self, solver, clauses, assumptions=()):
        model = solver.get_model()
        self.assertIsNotNone(model)
        true_literals = set(model)
        self.assertTrue(all(any(lit in true_literals for lit in c) for c in clauses), (clauses, model))
        self.assertTrue(all(lit in true_literals for lit in assumptions), (assumptions, model))

    def assert_base_answer(self, solver, clauses):
        expected = oracle(clauses)
        result = solver.solve()
        self.assertIs(result, expected, clauses)
        if result:
            self.assert_model_satisfies(solver, clauses)
        else:
            proof = solver.get_proof()
            self.assertTrue(proof, "UNSAT result had no DRUP proof")
            steps = check_proof(max_variable(clauses), clauses, proof)
            self.assertGreater(steps, 0)

    def test_all_two_variable_cnfs_incremental_assumptions_and_proofs(self):
        universe = cnf_clauses(2)
        assignments = list(product((False, True), repeat=2))
        for mask in range(1 << len(universe)):
            formula = [c for i, c in enumerate(universe) if mask >> i & 1]
            for blockers in (False, True):
                with self.subTest(formula=formula, blockers=blockers), SynSatSolver(
                        blocking_literals=blockers) as solver:
                    solver.set_proof_enabled(True)
                    prefix = []
                    for clause in formula:
                        self.assertTrue(solver.add_clause(clause) or not oracle(prefix + [clause]))
                        prefix.append(clause)
                        self.assert_base_answer(solver, prefix)

                    for values in assignments:
                        assumptions = tuple((i + 1) if value else -(i + 1)
                                            for i, value in enumerate(values))
                        expected = oracle(formula + [[lit] for lit in assumptions])
                        result = solver.solve(assumptions)
                        self.assertIs(result, expected, (formula, assumptions, blockers))
                        if result:
                            self.assert_model_satisfies(solver, formula, assumptions)

                    # Re-solving without assumptions checks that assumption decisions were undone.
                    self.assert_base_answer(solver, formula)

    def test_three_variable_formulas_against_exhaustive_oracle(self):
        universe = cnf_clauses(3)
        formulas = (combo for count in range(4) for combo in combinations(universe, count))
        rng = random.Random(0x5A71)
        random_formulas = []
        literals = (-3, -2, -1, 1, 2, 3)
        for _ in range(300):
            random_formulas.append(tuple(tuple(rng.sample(literals, rng.randint(1, 3)))
                                         for _ in range(rng.randint(4, 10))))

        for formula in (*formulas, *random_formulas):
            clauses = [list(c) for c in formula]
            with self.subTest(clauses=clauses), SynSatSolver(
                    bootstrap_with=clauses, blocking_literals=True) as solver:
                solver.set_proof_enabled(True)
                self.assert_base_answer(solver, clauses)

    def test_larger_random_cnfs_and_pigeonhole_proof(self):
        rng = random.Random(0xC0FFEE)
        literals = (-5, -4, -3, -2, -1, 1, 2, 3, 4, 5)
        for case in range(160):
            clauses = [rng.sample(literals, rng.randint(2, 5))
                       for _ in range(rng.randint(12, 35))]
            with self.subTest(case=case), SynSatSolver(bootstrap_with=clauses) as solver:
                solver.set_proof_enabled(True)
                self.assert_base_answer(solver, clauses)

        php = pigeonhole_cnf(6, 5)
        with SynSatSolver(bootstrap_with=php, reduce_interval=4) as solver:
            solver.set_proof_enabled(True)
            self.assertFalse(solver.solve(), "PHP(6,5) must be UNSAT")
            stats = solver.accum_stats()
            self.assertGreater(stats["conflicts"], 0, stats)
            self.assertGreater(check_proof(30, php, solver.get_proof()), 0)
            print(f"  PHP(6,5): conflicts={stats['conflicts']} learned={stats['learned']} "
                  f"deleted={stats['deleted']}")

    def test_each_reduction_policy_on_sat_and_conflict_cases(self):
        cases = [([[1, 2], [-1, 3], [-3, 2]], True),
                 ([[1, 2, 3], [1, 2, -3], [1, -2, 3], [1, -2, -3],
                   [-1, 2, 3], [-1, 2, -3], [-1, -2, 3], [-1, -2, -3]], False)]
        for policy in ("lbd", "size", "scope", "tiered-lbd"):
            for clauses, expected in cases:
                with self.subTest(policy=policy, expected=expected), SynSatSolver(
                        bootstrap_with=clauses, reduce_policy=policy) as solver:
                    solver.set_proof_enabled(True)
                    result = solver.solve()
                    self.assertIs(result, expected)
                    if result:
                        self.assert_model_satisfies(solver, clauses)
                    else:
                        self.assertGreater(check_proof(max_variable(clauses), clauses, solver.get_proof()), 0)

    def test_synthesis_aware_branching_preserves_answers_and_proofs(self):
        formulas = [
            [[1, 2], [-1, 3], [-2, 3]],
            pigeonhole_cnf(3, 2),
        ]
        for clauses in formulas:
            for synthesis_branching in (False, True):
                with self.subTest(clauses=clauses, synthesis_branching=synthesis_branching), SynSatSolver(
                        pool=_StressScopePool(), synthesis_branching=synthesis_branching,
                        reduce_policy="tiered-lbd", restart_policy="dynamic-lbd") as solver:
                    solver.set_proof_enabled(True)
                    for clause in clauses:
                        solver.add_clause(clause)
                    self.assert_base_answer(solver, clauses)

    def test_forward_clause_subsumption_is_sound_and_indexed(self):
        clauses = [[1, 2], [1, 2, 3], [-1, 4], [-2, 4], [-4]]
        for enabled in (False, True):
            with self.subTest(enabled=enabled), SynSatSolver(
                    clause_subsumption=enabled) as solver:
                for clause in clauses:
                    solver.add_clause(clause)
                self.assertFalse(solver.solve())
                self.assertEqual(solver.accum_stats()["subsumed_clauses"], int(enabled))
                self.assertEqual(solver.nof_clauses(), len(clauses) - int(enabled))

    def test_binary_implication_path_simplification_and_proof(self):
        redundant = [[1, 2], [1, 3], [-3, 2]]
        blockers = [[(v if bit else -v) for v, bit in enumerate(bits, 1)]
                    for bits in product((False, True), repeat=3)]
        clauses = redundant + blockers
        for enabled in (False, True):
            with self.subTest(enabled=enabled), SynSatSolver(
                    binary_implication_simplification=enabled) as solver:
                for clause in clauses:
                    solver.add_clause(clause)
                solver.set_proof_enabled(True)
                self.assertFalse(solver.solve())
                self.assertEqual(solver.accum_stats()["binary_clauses_simplified"], int(enabled))
                self.assertGreater(check_proof(max_variable(clauses), clauses, solver.get_proof()), 0)

    def test_blocking_literal_fast_path_and_differential_answers(self):
        # The negative unit falsifies the first watched literal while the
        # positive unit makes its remembered blocker true.
        clauses = [[1, 2, 3], [-1], [2]]
        with SynSatSolver(bootstrap_with=clauses, blocking_literals=True) as solver:
            self.assertTrue(solver.solve())
            stats = solver.accum_stats()
            self.assertGreater(stats["watcher_blocker_hits"], 0)
            self.assertEqual(stats["watcher_visits"],
                             stats["watcher_blocker_hits"] + stats["watcher_clause_fetches"])
            self.assert_model_satisfies(solver, clauses)
        with SynSatSolver(bootstrap_with=clauses, blocking_literals=False) as solver:
            self.assertTrue(solver.solve())
            stats = solver.accum_stats()
            self.assertEqual(stats["watcher_blocker_hits"], 0)
            self.assertEqual(stats["watcher_visits"], stats["watcher_clause_fetches"])

        rng = random.Random(0xB10C)
        literals = (-6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6)
        for case in range(120):
            formula = [rng.sample(literals, rng.randint(1, 5))
                       for _ in range(rng.randint(5, 24))]
            expected = oracle(formula)
            with self.subTest(case=case), SynSatSolver(
                    bootstrap_with=formula, blocking_literals=True) as solver:
                solver.set_proof_enabled(True)
                result = solver.solve()
                self.assertIs(result, expected, (case, formula))
                if result:
                    self.assert_model_satisfies(solver, formula)
                else:
                    self.assertGreater(
                        check_proof(max_variable(formula), formula, solver.get_proof()), 0
                    )

    def test_reduction_deletion_on_conflict_heavy_formula(self):
        # Every clause blocks exactly one of the 2^5 assignments, so the whole CNF is UNSAT.
        # Its 5-literal clauses cause non-binary learned clauses, exercising actual DB deletion.
        nvars = 5
        clauses = [[(i + 1) if not (row >> i & 1) else -(i + 1) for i in range(nvars)]
                   for row in range(1 << nvars)]
        for policy in ("lbd", "size", "scope", "tiered-lbd"):
            options = {"pool": _StressScopePool()} if policy == "scope" else {}
            with self.subTest(policy=policy), SynSatSolver(
                    bootstrap_with=clauses, reduce_policy=policy, reduce_interval=1,
                    **options) as solver:
                solver.set_proof_enabled(True)
                self.assertFalse(solver.solve())
                stats = solver.accum_stats()
                self.assertGreater(stats["learned"], 0, stats)
                self.assertGreater(stats["deleted"], 0, (policy, stats))
                self.assertGreater(check_proof(nvars, clauses, solver.get_proof()), 0)
                print(f"  deletion stress {policy}: conflicts={stats['conflicts']} "
                      f"learned={stats['learned']} deleted={stats['deleted']}")

    def test_compacting_gc_relocates_reasons_and_dynamic_lbd(self):
        # Force repeated learned-clause reduction while proof logging is active.
        # GC must remap live reasons and preserve/compact the watch lists without
        # changing the UNSAT result or invalidating the independently checked proof.
        clauses = pigeonhole_cnf(6, 5)
        with SynSatSolver(bootstrap_with=clauses, reduce_policy="tiered-lbd",
                          reduce_interval=4, restart_policy="dynamic-lbd") as solver:
            solver.set_proof_enabled(True)
            self.assertFalse(solver.solve())
            stats = solver.accum_stats()
            self.assertGreater(stats["garbage_collections"], 0, stats)
            self.assertGreater(stats["clauses_relocated"], 0, stats)
            self.assertGreater(stats["watcher_clause_remaps"], 0, stats)
            self.assertGreater(stats["binary_clause_remaps"], 0, stats)
            self.assertGreater(stats["long_clause_literal_scans"], 0, stats)
            self.assertGreater(stats["deleted"], 0, stats)
            self.assertGreater(check_proof(30, clauses, solver.get_proof()), 0)

        rng = random.Random(0xC011EC7)
        literals = (-5, -4, -3, -2, -1, 1, 2, 3, 4, 5)
        for case in range(60):
            formula = [rng.sample(literals, rng.randint(2, 5))
                       for _ in range(rng.randint(12, 30))]
            expected = oracle(formula)
            with self.subTest(case=case), SynSatSolver(
                    bootstrap_with=formula, reduce_policy="tiered-lbd",
                    reduce_interval=2, restart_policy="dynamic-lbd") as solver:
                result = solver.solve()
                self.assertIs(result, expected, (case, formula))
                if result:
                    self.assert_model_satisfies(solver, formula)

    def test_asynchronous_interrupt_returns_unknown_and_solver_recovers(self):
        variable_count = 500000
        clauses = [[1, variable_count]]
        with SynSatSolver(bootstrap_with=clauses) as solver:
            result = {}
            started = threading.Event()

            def solve_in_background():
                started.set()
                result["answer"] = solver.solve()

            worker = threading.Thread(target=solve_in_background)
            worker.start()
            self.assertTrue(started.wait(timeout=2), "solver thread failed to start")
            time.sleep(0.001)
            solver.interrupt()
            worker.join(timeout=10)
            self.assertFalse(worker.is_alive(), "interrupt did not stop the active search")
            self.assertIsNone(result.get("answer"), "interrupted search should return UNKNOWN")
            solver.clear_interrupt()
            self.assertTrue(solver.solve())
            self.assert_model_satisfies(solver, clauses)

    def test_mid_watchlist_interrupt_replays_root_assignment(self):
        # A single root assignment has a wide watch list. Interrupting while it
        # is being scanned must leave the propagation cursor on that assignment
        # so a later solve call rechecks the retained prefix as well as suffix.
        watcher_count = 1000000
        clauses = [[1, variable] for variable in range(2, watcher_count + 2)]
        clauses.append([-1])
        with SynSatSolver(bootstrap_with=clauses) as solver:
            result = {}
            started = threading.Event()

            def solve_in_background():
                started.set()
                result["answer"] = solver.solve()

            worker = threading.Thread(target=solve_in_background)
            worker.start()
            self.assertTrue(started.wait(timeout=2), "solver thread failed to start")
            time.sleep(0.002)
            solver.interrupt()
            worker.join(timeout=10)
            self.assertFalse(worker.is_alive(), "interrupt did not stop the active search")
            self.assertIsNone(result.get("answer"), "interrupted search should return UNKNOWN")
            partial_visits = solver.accum_stats()["binary_visits"]
            self.assertGreater(partial_visits, 0, "test did not reach the wide implication list")
            self.assertLess(partial_visits, watcher_count,
                            "test must interrupt before the implication list finishes")

            solver.clear_interrupt()
            self.assertTrue(solver.solve())
            total_visits = solver.accum_stats()["binary_visits"]
            self.assertGreater(total_visits, watcher_count,
                               "resume should replay the partially scanned implication list")
            self.assert_model_satisfies(solver, clauses)

    def test_cube_search_witness_passes_independent_full_table_checker(self):
        masks = ref.graph_terms(2, [(0, 1)])
        cube = (0, 0, 1)  # AND(x0, x1), the exact one-gate witness.
        result = cube_search.run_cube((2, masks, 1, "synsat", cube, False, False,
                                       {"synsat_reduce": "scope"}))
        _, status, gates, _, detail = result
        self.assertEqual(status, "WITNESS", detail)
        truth = ref.truth_table(2, masks)
        self.assertTrue(ref.check_witness(2, truth, gates, basis="general"), gates)

    def test_four_input_free_not_cnf_matches_independent_reference(self):
        # The 4-vertex graph 0-1, 0-3, 1-2 has a recorded four-gate minimum.
        terms = (3, 6, 9)
        truth = ref.truth_table(4, terms)
        cases = ((3, False, True), (4, True, True), (7, True, False))
        for budget, expected_sat, brute_check in cases:
            with self.subTest(budget=budget):
                if brute_check:
                    brute = ref.brute_exists(4, truth, budget, basis="general", all_read=True)
                    self.assertEqual(brute is not None, expected_sat)
                if budget == 7:
                    baseline, _ = ref.sat_exists(4, truth, budget, basis="general",
                                                  solver="glucose4", seconds=30)
                    self.assertIsNotNone(baseline, "independent Glucose reference did not find SAT")
                with patch.object(ref, "IDPool", _capture_reference_pool), \
                        patch.object(ref, "Solver", _ReferenceSynSat):
                    gates, info = ref.sat_exists(4, truth, budget, basis="general", proof=True,
                                                  seconds=30)
                self.assertEqual(gates is not None, expected_sat)
                if expected_sat:
                    self.assertTrue(ref.check_witness(4, truth, gates, basis="general"), gates)
                else:
                    self.assertGreater(check_proof(info["vars"], info["cnf"], info["proof"]), 0)

        cubes = ([(op, left, right) for op in (0, 1) for right in range(4) for left in range(right)] +
                 [(2, i, i) for i in range(4)])
        unsat_rows = [cube_search.run_cube((4, terms, 3, "synsat", cube, False, False, {}))
                      for cube in cubes]
        self.assertEqual(len(unsat_rows), 16)
        self.assertTrue(all(status == "UNSAT" for _, status, *_ in unsat_rows),
                        [(cube, status, detail) for cube, status, _, _, detail in unsat_rows
                         if status != "UNSAT"])

        witness = None
        for cube in cubes:
            result = cube_search.run_cube((4, terms, 4, "synsat", cube, False, False, {}))
            if result[1] == "WITNESS":
                witness = result[2]
                break
        self.assertIsNotNone(witness, "no cube produced the known four-gate witness")
        self.assertTrue(ref.check_witness(4, truth, witness, basis="general"), witness)

    def test_free_not_aig_xor_matches_function_oracle_and_certificates(self):
        # XOR of two inputs needs three binary AIG nodes when NOT edges are free.
        n, tt = 2, 0b0110
        full = (1 << (1 << n)) - 1
        case = {"name": "xor2", "n": n, "tt": tt, "tt_hex": format(tt, "x"), "minimum": 3}
        self.assertNotIn(tt, aig_function_oracle(n, 2, n + 2))
        self.assertIn(tt, aig_function_oracle(n, 3, n + 3))

        for budget, expected in ((2, False), (3, True)):
            cnf, meta, pool = build_cnf(case, budget)
            for policy in ("lbd", "size", "scope"):
                with self.subTest(budget=budget, policy=policy), SynSatSolver(
                        bootstrap_with=cnf.clauses, pool=pool, n_inputs=n,
                        reduce_policy=policy) as solver:
                    if not expected:
                        solver.set_proof_enabled(True)
                    result = solver.solve()
                    self.assertIs(result, expected)
                    if expected:
                        gates, output = aig_witness(n, meta,
                                                    {lit for lit in solver.get_model() if lit > 0})
                        self.assertEqual(len(gates), budget)
                        self.assertTrue(verify_aig(n, tt, full, gates, output), (gates, output))
                    else:
                        proof = solver.get_proof()
                        self.assertGreater(check_proof(cnf.n, cnf.clauses, proof), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)

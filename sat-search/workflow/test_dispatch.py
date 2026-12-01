"""Regression coverage for the desk statement, synthesis, and checker boundaries."""

from dataclasses import replace
import itertools
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cascade import Witness, check_witness, construct, exact_sat, monotone_conflict
from classify import classify, classify_value
from common import file_hash, write_json
from dispatch import solve
from lean_bridge import counterexample, render
from pnp_adapter import Desk, DeskError, Unit


RECT = "PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 2) (v : Fin 2) => (9 : ℕ).testBit (2 * u.val + v.val)) 3"
PAIR = (
    "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2 ∧ "
    "∀ i j : Fin 2, C.eval (List.ofFn fun k : Fin 2 => decide (k = i ∨ k = j)) = "
    "(9 : ℕ).testBit (2 * min i.val j.val + max i.val j.val)"
)
TABLE = "∀ i : Fin 3, (5 : ℕ).testBit i.val = (7 : ℕ).testBit i.val"
MODULE = "PEqualNP.Outside.L_meta_900001"


class DispatchTests(unittest.TestCase):
    def test_exact_promises_and_near_misses(self):
        rectangle = classify(RECT, "search")
        self.assertEqual(rectangle.rows, ((5, True), (9, False), (6, False), (10, True)))
        pair = classify(PAIR, "search")
        self.assertEqual(pair.rows, ((1, True), (3, False), (2, True)))
        self.assertEqual(monotone_conflict(replace(pair, basis="Monotone2")), (1, 3))
        self.assertIsNone(monotone_conflict(pair))
        self.assertIsNone(classify(RECT + " ∧ True", "search"))
        self.assertIsNone(classify(RECT.replace("2 * u", "3 * u"), "search"))
        self.assertIsNone(classify(PAIR.replace("fun k : Fin 2", "fun k : Fin 3"), "search"))
        self.assertIsNone(classify(RECT, "cut"))
        self.assertEqual(classify_value(RECT[:-1] + "@@VALUE@@", 1, 10).budget, 0)
        self.assertIsNone(classify_value(RECT.replace("9", "@@VALUE@@"), 1, 10))

    def test_witness_and_minimum_zero(self):
        spec = classify(RECT, "search")
        witness = construct(spec)
        self.assertTrue(check_witness(spec, witness))
        self.assertFalse(check_witness(replace(spec, budget=2), witness))
        self.assertFalse(check_witness(spec, Witness((("not", (4, 0)),), 4)))
        self.assertTrue(check_witness(replace(spec, basis="FanInTwo", rows=((0, True),)),
                                      Witness((("not", (9, 0)),), 4)))
        source = render(MODULE, RECT, ["Mathlib", "PEqualNP.Defs"], spec, "check", witness)
        self.assertIn(RECT, source)
        self.assertNotIn("sorry", source)
        self.assertNotIn("native_decide", source)
        value_unit = Unit({"id": "L-meta-900001"}, "value")
        zero = replace(spec, budget=0)
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            self.assertEqual(solve(zero, value_unit, folder, folder, 1)["status"], "open")
            projection = replace(zero, rows=tuple((mask, bool(mask & 1)) for mask, _ in zero.rows))
            self.assertEqual(solve(projection, value_unit, folder, folder, 1)["value"], 0)
            one_statement = RECT.replace("(9 :", "(1 :")[:-1] + "1"
            one = classify(one_statement, "value")
            value_unit = Unit({"id": value_unit.id, "value_max": 3}, "value")
            verdict = solve(replace(one, budget=0), value_unit, folder, folder, 1)
            self.assertEqual(verdict["value"], 1)
            self.assertIn("List.getD_eq_default", render(
                MODULE, one_statement, ["PEqualNP.Defs.Represents"], one, "check",
                Witness.decode(verdict["witness"]), minimum=1))

    def test_checker_polarity(self):
        unit = Unit.decode({"gap": {"id": "L-meta-900001", "kind": "refute", "statement": TABLE}})
        spec = classify(unit.statement, unit.kind)
        self.assertEqual(counterexample(spec), 1)
        self.assertIn(f"¬ ({TABLE})", render(MODULE, TABLE, [], spec, unit.mode, 1))
        with self.assertRaises(ValueError):
            render(MODULE, TABLE, [], spec, "refute", 2)
        with self.assertRaises(DeskError):
            Unit.decode({"gap": {"id": unit.id, "kind": "check"},
                         "lease": {"terms": {"kind": "refute"}}})

    def test_small_sat_encoding_against_direct_enumeration(self):
        base = classify(PAIR, "search")
        try:
            sample = exact_sat(base)
        except (ImportError, FileNotFoundError) as exc:
            self.skipTest(str(exc))
        self.assertEqual(sample["status"], "candidate")
        self.assertTrue(check_witness(base, Witness.decode(sample["witness"])))
        for basis, budget, targets in itertools.product(("FanInTwo", "Monotone2"), (0, 1), range(8)):
            spec = replace(base, basis=basis, budget=budget,
                           rows=tuple((mask, bool(targets & (1 << i))) for i, (mask, _) in enumerate(base.rows)))
            ops = ("and", "or", "not") if basis == "FanInTwo" else ("and", "or")
            networks = [()]
            if budget:
                networks.extend(((op, pins),) for op in ops for arity in range(3)
                                for pins in itertools.product(range(3), repeat=arity))
            feasible = any(check_witness(spec, Witness(gates, out))
                           for gates in networks for out in range(3 + len(gates)))
            answer = exact_sat(spec)
            self.assertEqual(answer["status"], "candidate" if feasible else "solver-unsat")
            if feasible:
                self.assertTrue(check_witness(spec, Witness.decode(answer["witness"])))

    def test_official_checks_bind_the_same_bytes_and_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "tools").mkdir()
            for name in ("pnp.sh", "check-lean.mjs"):
                (root / "tools" / name).touch()
            with patch("pnp_adapter.shutil.which", return_value="present"):
                desk = Desk(root, bash="bash")
            gap = {"id": "L-meta-900001", "kind": "refute", "module": MODULE,
                   "file": "lean/PEqualNP/Outside/L_meta_900001.lean", "statement": TABLE}
            record = {"gap": gap, "lease": {"id": "synthetic-lease"}}
            unit = Unit.decode(record, live=True)
            write_json(desk.state / f"{unit.id}.json", record)
            file = desk.proof_path(unit)
            file.parent.mkdir(parents=True)
            file.write_text("synthetic proof bytes", encoding="utf-8")
            sha = file_hash(file)
            marker = desk.state / f"{unit.id}.checked"
            statement = root / "statement.txt"
            statement.write_text(TABLE, encoding="utf-8")
            result = {"returncode": 0, "interrupted": False, "timeout": False}
            with patch.object(desk, "_pnp", return_value=result):
                self.assertEqual(desk.check(unit, statement, root, 1, 1)["status"], "checked-bytes-missing")
                marker.write_text(f"{sha} {gap['file']}\n", encoding="utf-8")
                stdout = root / "stdout"
                stdout.write_text('MANIFEST {"rests_on":[{"module":"' + MODULE +
                                  '","sha256":"' + sha + '"}]}\nACCEPTED (refute): ' + MODULE + '; test\n',
                                  encoding="utf-8")
                with patch("pnp_adapter.run_logged", return_value={**result, "stdout": str(stdout)}) as checker:
                    self.assertEqual(desk.check(unit, statement, root, 1, 1)["status"], "verified")
                    self.assertEqual(checker.call_args.args[0][-1], "refute")

    def test_acquisition_cannot_adopt_a_lease_already_present(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "tools").mkdir()
            for name in ("pnp.sh", "check-lean.mjs"):
                (root / "tools" / name).touch()
            with patch("pnp_adapter.shutil.which", return_value="present"):
                desk = Desk(root, bash="bash")
            uid = "L-meta-900001"
            record = {"gap": {"id": uid, "kind": "check", "statement": RECT},
                      "lease": {"id": "synthetic-lease", "terms": {"kind": "search"}}}

            def next_command(_, __, *args):
                self.assertEqual(args, ("next", "--another", "--kind", "search", "--unit", uid))
                write_json(desk.state / ".last.json", record)
                write_json(desk.state / f"{uid}.json", record)
                stdout = root / "stdout"
                stdout.write_text(f"UNIT       {uid} - title\nLEASE      synthetic-lease until then\n",
                                  encoding="utf-8")
                return {"returncode": 0, "interrupted": False, "timeout": False, "stdout": str(stdout)}

            with patch.object(desk, "_pnp", side_effect=next_command):
                self.assertEqual(desk.acquire(root, 1, "search", uid).id, uid)
                self.assertNotIn("synthetic-lease", (root / "stdout").read_text(encoding="utf-8"))
                with self.assertRaises(DeskError):
                    desk.acquire(root, 1, "search", uid)

    def test_posix_checker_requirement_is_detected_before_windows_acquisition(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tools/bin").mkdir(parents=True)
            (root / "tools/pnp.sh").touch()
            (root / "tools/bin/lake").write_text("#!/usr/bin/env bash\n", encoding="utf-8")
            (root / "tools/check-lean.mjs").write_text("spawnSync(SHIM, args)", encoding="utf-8")
            windows = SimpleNamespace(name="nt", environ=os.environ)
            with patch("pnp_adapter.os", windows), patch("pnp_adapter.shutil.which", return_value="present"):
                with self.assertRaisesRegex(DeskError, "POSIX runtime"):
                    Desk(root, bash="bash")


if __name__ == "__main__":
    unittest.main()

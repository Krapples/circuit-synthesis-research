import json
from pathlib import Path
import tempfile
import unittest

from handoff import make_packet, validate_report


class HandoffTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.path = Path(self.tmp.name) / "result.json"
        self.target = self.path.with_name("target.json")
        self.target.write_text(json.dumps({"unit": "L-meta-1", "kind": "search", "mode": "check", "statement": "exact statement"}))

    def packet(self, status, report=None, **extra):
        result = {"unit": "L-meta-1", "kind": "search", "mode": "check", "status": status, **extra}
        self.path.write_text(json.dumps(result))
        return make_packet(self.path, report)

    def test_routes(self):
        for status, role in (("verified", "Sol"), ("solver-unsat", "Sol"), ("invalid-witness", "Sol"),
                             ("unsupported", "Luna"), ("build-open", "Luna"), ("prepared-unchecked", "tools"),
                             ("repeated-unit", "hold"), ("new-status", "hold")):
            with self.subTest(status=status):
                self.assertEqual(self.packet(status)["role"], role)
        self.assertIn("not submitted", self.packet("verified")["evidence"])
        self.assertIn("formal exclusion open", self.packet("solver-unsat")["evidence"])

    def test_no_raw_logs_or_lease_credentials(self):
        packet = self.packet("open", lease="private-token", reason="private-error", run={"stdout": "private-log"},
                             witness={"gates": [["and", [0, 1]]]}, scope={"budget": 3, "basis": "FanInTwo",
                             "extra": "private-scope"})
        self.assertEqual(packet["witness_gates"], 1)
        self.assertEqual(packet["scope"], {"budget": 3, "basis": "FanInTwo"})
        self.assertEqual(len(packet["target_sha256"]), 64)
        self.assertNotIn("private-", json.dumps(packet))
        self.assertEqual(packet["target"], str(self.target.resolve()))

    def test_hold_overrides_escalation(self):
        report = {"findings": ["lemma at file:1"], "failed": [], "obligation": "prove X",
                  "next": "review lemma", "needs_sol": True}
        self.assertEqual(self.packet("open", report)["role"], "Sol")
        self.assertEqual(self.packet("open", report, lease="ownership-changed")["role"], "hold")
        self.target.unlink()
        self.assertEqual(self.packet("open", report)["category"], "missing-target")

    def test_reject_mismatch_and_unbounded_report(self):
        self.target.write_text(json.dumps({"unit": "L-meta-2"}))
        with self.assertRaisesRegex(ValueError, "disagree"):
            self.packet("open")
        with self.assertRaises(ValueError):
            validate_report({"findings": ["x" * 401], "failed": [], "obligation": "x",
                             "next": "x", "needs_sol": True})
        with self.assertRaises(ValueError):
            validate_report({"findings": ["x" * 400] * 8, "failed": ["x" * 400] * 8,
                             "obligation": "x", "next": "x", "needs_sol": True})


if __name__ == "__main__":
    unittest.main()

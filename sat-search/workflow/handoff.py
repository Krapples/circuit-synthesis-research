"""Compact, read-only agent routing for a completed dispatcher attempt."""

import argparse
import hashlib
import json
from pathlib import Path
import re


# These are routing suggestions, not evidence grades or authorization to act.
ROUTES = {
    "verified": ("Sol", "review", "Review the exact checked proof and audit before any official submission."),
    "unsupported": ("Luna", "classification", "Retrieve the exact statement and applicable definitions, lemmas and prior results."),
    "solver-unsat": ("Sol", "mathematics", "Find a sound formal exclusion; a solver verdict alone is not a proof."),
    "invalid-witness": ("Sol", "correctness", "Investigate the witness or encoding discrepancy before further search."),
    "bridge-open": ("Luna", "proof-bridge", "Diagnose the proof emitter and retrieve the relevant upstream lemmas."),
    "build-open": ("Luna", "proof-diagnostic", "Report the first actionable Lean error and its exact goal."),
    "checker-rejected": ("Luna", "proof-diagnostic", "Classify the rejection; escalate statement, axiom or soundness issues."),
    "checker-open": ("Luna", "verification", "Diagnose the checker fault or timeout; do not grade the proof as verified."),
    "checked-bytes-missing": ("Luna", "verification", "Investigate the missing or mismatched checked-byte receipt."),
    "desk-check-open": ("Luna", "verification", "Diagnose the desk check failure without altering another session's work."),
    "prepared-unchecked": ("tools", "verification", "Run the supported official verification workflow before assigning a proof grade."),
    "open": ("Luna", "investigation", "Retrieve prior evidence, diagnose the bottleneck and propose a bounded next step."),
    "interrupted": ("Luna", "investigation", "Inspect saved evidence and interruption scope before considering a retry."),
    "repeated-unit": ("hold", "duplicate", "Stop acquisition and inspect the existing research record."),
}
HOLD = {"upstream-stop", "ownership-changed", "lease-lost-or-withdrawn", "release-unconfirmed"}
REPORT_FIELDS = {"findings", "failed", "obligation", "next", "needs_sol"}


def load(path):
    with Path(path).open(encoding="utf-8-sig") as stream:
        return json.load(stream)


def validate_report(report):
    """Bound Luna's optional digest; preserve full evidence in separate files."""
    if not isinstance(report, dict) or set(report) != REPORT_FIELDS:
        raise ValueError("report must contain findings, failed, obligation, next and needs_sol")
    if type(report["needs_sol"]) is not bool:
        raise ValueError("needs_sol must be Boolean")
    for field in ("findings", "failed"):
        items = report[field]
        if not isinstance(items, list) or len(items) > 8 or any(
            not isinstance(item, str) or not item.strip() or len(item) > 400 for item in items
        ):
            raise ValueError(f"{field}: at most eight nonempty strings of at most 400 characters")
    for field in ("obligation", "next"):
        value = report[field]
        if not isinstance(value, str) or not value.strip() or len(value) > 600:
            raise ValueError(f"{field}: expected a nonempty string of at most 600 characters")
    if len(json.dumps(report, ensure_ascii=False)) > 4800:
        raise ValueError("report exceeds the 4800-character context budget; move detail to artifacts")
    return report


def make_packet(result_path, report=None):
    """Read only the result and its pinned target, never private desk state or logs."""
    path = Path(result_path).resolve()
    result = load(path)
    if not isinstance(result, dict) or not isinstance(result.get("unit"), str) or not re.fullmatch(
        r"L-[a-z]+-[0-9]+", result["unit"]
    ):
        raise ValueError("invalid dispatcher result unit")
    status = result.get("status")
    if not isinstance(status, str):
        raise ValueError("invalid dispatcher status")
    role, category, action = ROUTES.get(status, ("hold", "unknown", "Inspect the unrecognized status before continuing."))
    lease = result.get("lease")
    if isinstance(lease, str) and lease in HOLD:
        role, category, action = "hold", "lease", "Stop desk actions; reconcile the official stop or lease state first."
    target = path.with_name("target.json")
    target_present = target.is_file()
    if target_present:
        pinned = load(target)
        if not isinstance(pinned, dict) or pinned.get("unit") != result["unit"]:
            raise ValueError("target and result unit disagree")
        if pinned.get("kind") != result.get("kind") or pinned.get("mode") != result.get("mode"):
            raise ValueError("target and result kind or mode disagree")
    elif role != "hold":
        role, category, action = "hold", "missing-target", "Recover the exact pinned statement before continuing."
    if report is not None:
        report = validate_report(report)
        if report["needs_sol"] and role == "Luna":
            role, category, action = "Sol", "escalated", "Review Luna's remaining obligation and cited evidence."
    packet = {
        "schema": "pnp-agent-handoff/1",
        "unit": result["unit"],
        "kind": result.get("kind") if result.get("kind") in {"search", "value", "prove", "refute", "cut"} else None,
        "mode": result.get("mode") if result.get("mode") in {"check", "refute"} else None,
        "status": status if status in ROUTES else "unrecognized",
        "role": role,
        "category": category,
        "next": action,
        "result": str(path),
        "target": str(target) if target_present else None,
        "instruction": "Read the exact pinned statement, imports and model before mathematical decisions. Follow artifact references only as needed.",
    }
    if target_present:
        packet["target_sha256"] = hashlib.sha256(target.read_bytes()).hexdigest()
    scope = result.get("scope")
    if isinstance(scope, dict):
        packet["scope"] = {key: value for key, value in scope.items() if (
            key in {"inputs", "budget", "cared_rows", "size"} and type(value) is int and value >= 0
            or key == "basis" and value in ("FanInTwo", "Monotone2")
            or key == "shape" and value in ("rect-bound", "rect-exists", "two-literal", "finite-equality")
        )}
    revision = result.get("revision")
    if isinstance(revision, str) and re.fullmatch(r"[0-9a-f]{40}", revision):
        packet["revision"] = revision
    witness = result.get("witness")
    if isinstance(witness, dict) and isinstance(witness.get("gates"), list):
        packet["witness_gates"] = len(witness["gates"])
    if status == "solver-unsat":
        packet["evidence"] = "solver verdict only; formal exclusion open"
    elif status == "verified":
        packet["evidence"] = "dispatcher reports official verification; not submitted or merged"
    if report is not None:
        packet["luna_report"] = report
    return packet


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("result", type=Path)
    parser.add_argument("--report", type=Path, help="optional bounded Luna report JSON")
    args = parser.parse_args()
    try:
        packet = make_packet(args.result, load(args.report) if args.report else None)
    except (OSError, ValueError, TypeError) as exc:
        parser.exit(1, f"handoff refused: {exc}\n")
    print(json.dumps(packet, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()

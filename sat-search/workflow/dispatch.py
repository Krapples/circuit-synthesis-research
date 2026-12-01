"""Dispatch bounded SynSat work through the official PEqualNP CLI."""

import argparse
from dataclasses import asdict, replace
import hashlib
from pathlib import Path
import sys
import time

from cascade import Witness, check_witness, construct, monotone_conflict
from classify import CircuitSpec, FiniteEquality, KINDS, classify, classify_value
from common import ROOT, atomic_text, file_hash, read_json, run_logged, write_json
from handoff import make_packet
from knowledge import recall, remember
from lean_bridge import counterexample, render
from pnp_adapter import Desk, DeskError, UNIT, Unit, succeeded


# Public upstream bbfe488b0803a516339933705139477f5168475b, normalized LF.
MODEL_FILES = {
    "CircuitLowerBounds": "695e454d3e424e2cae4fa4677741681eac11de0462d0d9bc087a0e6a6ba03f69",
    "MetaComplexity": "863a9682c4e45a88aa71112f51d40cd2e308d2790acbcbcc4cf388cc8e8ce303",
    "MetaComplexityLgpMono": "dfecf7726cea5a2adbf2976c6e4aac2a4fe5c968713ba6ec84b267753b55c969",
    "Represents": "09f0390f30f5da016ecf83a5fbf2d6f52446f70bdf425103a82ffca08bce6f03",
}


def model_matches(root):
    for module, expected in MODEL_FILES.items():
        source = root / "lean/PEqualNP/Defs" / f"{module}.lean"
        if not source.is_file() or hashlib.sha256(source.read_bytes().replace(b"\r\n", b"\n")).hexdigest() != expected:
            return False
    return True


def solve(spec, unit, folder, state, seconds, cancel=None):
    if isinstance(spec, FiniteEquality):
        row = counterexample(spec)
        if (unit.mode == "refute") == (row is not None):
            return {"status": "candidate", "method": "finite-equality", "row": row}
        return {"status": "open", "reason": "finite evaluation gives the opposite polarity"}
    if spec.budget == 0 and unit.kind == "value":
        witness = construct(spec)
        if witness:
            return {"status": "candidate", "method": "zero is the least natural bound",
                    "witness": asdict(witness), "value": 0}
        if spec.shape == "rect-bound" and unit.gap.get("value_max", 0) >= 1:
            if witness := construct(replace(spec, budget=1)):
                return {"status": "candidate", "method": "one-gate construction and zero-gate exclusion",
                        "witness": asdict(witness), "value": 1}
        return {"status": "open", "reason": "this positive minimum requires additional formal lower-bound evidence"}
    witness = recall(state, spec)
    if witness:
        return {"status": "candidate", "method": "reused-witness", "witness": asdict(witness)}
    witness = construct(spec)
    if witness:
        return {"status": "candidate", "method": "construction", "witness": asdict(witness)}
    if spec.budget == 0:
        return {"status": "open", "reason": "no zero-gate projection or constant matches the promised rows"}
    if conflict := monotone_conflict(spec):
        return {"status": "open", "reason": "monotonicity obstructs the circuit; no Lean certificate was emitted",
                "monotonicity_conflict": conflict}
    query = folder / "sat-request.json"
    answer = folder / "sat-result.json"
    write_json(query, asdict(spec))
    result = run_logged([sys.executable, "-B", str(Path(__file__).with_name("cascade.py")), str(query), str(answer)],
                        ROOT, folder / "synsat", seconds, cancel=cancel)
    if not succeeded(result) or not answer.is_file():
        return {"status": "open", "reason": "SynSat timed out, was interrupted or failed", "run": result}
    verdict = read_json(answer)
    verdict["run"] = result
    return verdict


def attempt(args, state, folder, unit, desk=None, previous_files=(), heartbeat=None, revision=None):
    template = unit.gap.get("template")
    write_json(folder / "target.json", {"unit": unit.id, "kind": unit.kind, "mode": unit.mode,
                                        "revision": revision, "imports": unit.imports,
                                        "statement": unit.gap.get("statement"), "template": template,
                                        "value_holes": unit.gap.get("value_holes"),
                                        "value_max": unit.gap.get("value_max")})
    spec = (classify_value(template, unit.gap.get("value_holes"), unit.gap.get("value_max"))
            if unit.kind == "value" else classify(unit.statement, unit.kind))
    result = {"unit": unit.id, "kind": unit.kind, "mode": unit.mode, "revision": revision}
    if spec is None:
        reason = ("official reduction workflow and a sound decomposition are required"
                  if unit.kind == "cut" else "unrecognized mathematical statement")
        return {**result, "status": "unsupported", "reason": reason}, unit
    if isinstance(spec, CircuitSpec):
        result["scope"] = {"shape": spec.shape, "inputs": spec.inputs, "budget": spec.budget,
                           "basis": spec.basis, "cared_rows": len(spec.rows)}
    elif isinstance(spec, FiniteEquality):
        result["scope"] = {"shape": "finite-equality", "size": spec.size}
    if desk and isinstance(spec, CircuitSpec) and not model_matches(desk.root):
        return {**result, "status": "unsupported", "reason": "upstream circuit definitions differ from the audited model"}, unit
    cancel = heartbeat.stop_work if heartbeat else None
    verdict = solve(spec, unit, folder, state, args.seconds, cancel)
    result.update(verdict)
    if verdict["status"] != "candidate":
        return result, unit
    if "value" in verdict:
        spec = replace(spec, budget=verdict["value"])
        result["scope"]["budget"] = spec.budget
    if isinstance(spec, CircuitSpec):
        evidence = Witness.decode(verdict["witness"])
        if not check_witness(spec, evidence):
            return {**result, "status": "invalid-witness"}, unit
    else:
        evidence = verdict["row"]
    if "value" in verdict:
        if desk:
            unit = desk.select_value(unit, verdict["value"], folder / "value", args.desk_seconds)
        else:
            value = verdict["value"]
            stem = f"V_{unit.id[2:].replace('-', '_')}__k{value}"
            unit = Unit({**unit.gap, "value": value, "module": f"PEqualNP.Outside.{stem}"}, unit.kind)
    statement = folder / "statement.txt"
    atomic_text(statement, unit.statement)
    candidate = folder / f"{unit.gap['module'].split('.')[-1]}.lean"
    try:
        proof = render(unit.gap["module"], unit.statement, unit.imports, spec, unit.mode, evidence,
                       minimum=verdict.get("value"))
    except ValueError as exc:
        return {**result, "status": "bridge-open", "reason": str(exc)}, unit
    atomic_text(candidate, proof)
    result["proof"] = str(candidate)
    result["statement"] = str(statement)
    if not desk or (cancel and cancel.is_set()):
        return {**result, "status": "prepared-unchecked"}, unit
    try:
        path = desk.replace_skeleton(unit, proof, previous_files)
        audit = desk.check(unit, statement, folder, args.build_seconds, args.checker_seconds, cancel)
    except (DeskError, OSError, ValueError) as exc:
        return {**result, "status": "desk-check-open", "reason": str(exc)}, unit
    result.update(status=audit["status"], audit=audit, desk_file=str(path))
    if audit["status"] == "verified":
        atomic_text(candidate, path.read_text(encoding="utf-8"))
        if isinstance(spec, CircuitSpec):
            try:
                remember(state, spec, evidence, candidate, audit, revision, unit.id)
            except (OSError, ValueError) as exc:
                result["knowledge_error"] = str(exc)
    return result, unit


def _cleanup(desk, unit, previous_files, result):
    if result["status"] == "verified" or not unit.gap.get("file") or not desk.owns(unit):
        return
    path = desk.proof_path(unit)
    if path.name in previous_files or not path.is_file():
        return
    proof = result.get("proof")
    if desk.is_skeleton(unit) or (proof and file_hash(path) == file_hash(proof)):
        path.unlink()


def add_arguments(parser):
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--desk", type=Path, help="configured PEqualNP desk checkout")
    source.add_argument("--record", type=Path, help="offline PEqualNP JSON record, with no official checks")
    parser.add_argument("--kind", choices=KINDS, default="search")
    parser.add_argument("--unit", help="request this exact live desk unit")
    parser.add_argument("--limit", type=int, default=1, help="maximum live acquisitions before a verified package")
    parser.add_argument("--workers", type=int, default=1, help="CPU worker ceiling (current backend uses one)")
    parser.add_argument("--seconds", type=float, default=60, help="per-unit SynSat wall-time cap")
    parser.add_argument("--desk-seconds", type=float, default=90, help="official sync/acquisition/value command cap")
    parser.add_argument("--build-seconds", type=float, default=300)
    parser.add_argument("--checker-seconds", type=float, default=600)
    parser.add_argument("--bash", help="override Bash executable")
    parser.add_argument("--node", default="node", help="override Node executable")


def run(args, state):
    from math import isfinite
    from research import record_progress

    if not 1 <= args.workers <= 22 or args.limit < 1:
        raise ValueError("use a positive acquisition limit and a worker ceiling between 1 and 22")
    caps = (args.seconds, args.desk_seconds, args.build_seconds, args.checker_seconds)
    if not all(isfinite(cap) and cap > 0 for cap in caps):
        raise ValueError("command time caps must be positive and finite")
    if args.unit and (args.record or args.limit != 1 or not UNIT.fullmatch(args.unit)):
        raise ValueError("--unit requires one live acquisition and an official unit id")
    if args.record and args.limit != 1:
        raise ValueError("--record processes one offline record")
    desk = Desk(args.desk, args.bash, args.node) if args.desk else None
    session = state / "dispatch" / str(time.time_ns())
    session.mkdir(parents=True)
    seen = set()
    for index in range(args.limit):
        folder = session / str(index + 1)
        folder.mkdir()
        if desk:
            revision = desk.sync(folder / "sync", args.desk_seconds)
            previous = {path.name for path in desk.outside.glob("*.lean")}
            unit = desk.acquire(folder / "acquire", args.desk_seconds, args.kind, args.unit)
            if unit is None:
                print('{"status":"no-unit"}', flush=True)
                break
        else:
            revision = None
            unit = Unit.decode(read_json(args.record), args.kind)
        duplicate = unit.id in seen
        seen.add(unit.id)
        original = unit
        result = {"unit": unit.id, "kind": unit.kind, "status": "interrupted"}
        if desk:
            with desk.heartbeat(unit, folder / "heartbeat") as heartbeat:
                try:
                    if duplicate:
                        result.update(status="repeated-unit", reason="the desk offered a unit already tried in this run")
                    else:
                        result, unit = attempt(args, state, folder, unit, desk, previous, heartbeat, revision)
                finally:
                    heartbeat.done.set()
                    heartbeat.thread.join()
                    result["lease"] = heartbeat.state
                    if heartbeat.state not in {"upstream-stop", "ownership-changed", "lease-lost-or-withdrawn"}:
                        reason = "out_of_time" if result.get("run", {}).get("timeout") else "other"
                        try:
                            result["lease"] = desk.release(original, reason, folder / "release")
                        except (OSError, ValueError) as exc:
                            result.update(lease="release-unconfirmed", release_error=str(exc))
                    if result["lease"] != "ownership-changed":
                        try:
                            _cleanup(desk, unit, previous, result)
                        except (OSError, ValueError) as exc:
                            result["cleanup_error"] = str(exc)
        else:
            result, unit = attempt(args, state, folder, unit)
        output = folder / "result.json"
        write_json(output, result)
        handoff = folder / "handoff.json"
        artifacts = [str(output)]
        next_action = None
        try:
            packet = make_packet(output)
            write_json(handoff, packet)
            artifacts.append(str(handoff))
            next_action = f"{packet['role']}: {packet['next']}"
        except (OSError, ValueError, TypeError) as exc:
            # Do not discard the original proof/search result if handoff generation fails.
            print(f"{unit.id} handoff-open: {type(exc).__name__}", file=sys.stderr, flush=True)
        status = result["status"]
        record_progress(state, unit.id, "lean_checked" if status == "verified" else "open",
                        f"SynSat desk dispatch: {status}", scope=f"{unit.kind}; {unit.mode}; {revision or 'offline'}",
                        obligation=None if status == "verified" else result.get("reason", "official verification remains open"),
                        artifacts=artifacts, lease_state=result.get("lease"),
                        next_action=next_action,
                        metrics={"solver_worker_seconds": result.get("run", {}).get("seconds", 0),
                                 "submitted": 0})
        print(f"{unit.id} {status} {output}", flush=True)
        audit = result.get("audit", {})
        if any(report.get("interrupted") for report in
               (result.get("run", {}), audit.get("build", {}), audit.get("checker", {}))):
            return 130
        if status == "verified" or duplicate or result.get("lease") in {
            "release-unconfirmed", "upstream-stop", "ownership-changed", "lease-lost-or-withdrawn"
        }:
            break
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state-dir", type=Path, default=ROOT / ".research")
    add_arguments(parser)
    args = parser.parse_args()
    try:
        return run(args, args.state_dir.resolve())
    except (DeskError, OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")
    except KeyboardInterrupt:
        return 130


if __name__ == "__main__":
    sys.exit(main())

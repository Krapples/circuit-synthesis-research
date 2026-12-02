#!/usr/bin/env python3
"""DRUP-certify reconstructed NPN4 budgets omitted by a lower-bound run.

Each query asks whether the target has an AIG with at most k two-input AND
gates (free edge/output inversion). The exact full truth table is encoded with
CEGAR disabled and unused gate steps allowed. A solver UNSAT is only counted
after the standalone DRUP checker accepts its CNF and proof. Timeouts, errors,
and missing artifacts remain OPEN. This is an after-the-fact certificate; it
does not claim which rule caused the historical run to skip a budget.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import subprocess
import time
from pathlib import Path
from typing import Any


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def json_records(text: str) -> list[dict[str, Any]]:
    records = []
    for line in text.splitlines():
        try:
            item = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(item, dict):
            records.append(item)
    return records


def one_job(job: dict[str, Any], synsat: Path, checker: Path,
            outdir: Path, seconds: float) -> dict[str, Any]:
    tt = int(job["truth_table"], 16)
    n, k = int(job["n"]), int(job["budget"])
    stem = outdir / f"{tt:0{max(4, (1 << n + 2) // 4)}x}-k{k}"
    prefix = stem.with_suffix("")
    command = [str(synsat), "--n", str(n), "--tt", hex(tt),
               "--start", str(k), "--max", str(k), "--no-cegar",
               "--no-all-steps-used", "--truth-table-ops", "--prefix-colex",
               "--blocking-literals", "--proof-prefix", str(prefix)]
    started = time.perf_counter()
    record: dict[str, Any] = {"target": job["target"], "truth_table": f"{tt:x}",
                              "n": n, "budget": k, "command": command,
                              "status": "OPEN"}
    try:
        proc = subprocess.run(command, text=True, capture_output=True,
                              timeout=seconds, check=False)
        records = json_records(proc.stdout)
        budget = next((r for r in records if r.get("k") == k), None)
        final = next((r for r in reversed(records) if "final" in r), None)
        stdout_path, stderr_path = prefix.with_suffix(".stdout.txt"), prefix.with_suffix(".stderr.txt")
        stdout_path.write_text(proc.stdout, encoding="utf-8")
        stderr_path.write_text(proc.stderr, encoding="utf-8")
        record.update(returncode=proc.returncode,
                      stdout_file=stdout_path.name, stdout_sha256=sha256(stdout_path),
                      stderr_file=stderr_path.name, stderr_sha256=sha256(stderr_path),
                      solver_budget_status=budget.get("status") if budget else None,
                      solver_final=final.get("final") if final else None)
        if proc.returncode != 0 or budget is None or budget.get("status") != "UNSAT":
            record["reason"] = "solver did not return UNSAT for the requested budget"
            return record
        cnf = Path(budget.get("proof_cnf", ""))
        drup = Path(budget.get("proof_drup", ""))
        if not cnf.is_file() or not drup.is_file():
            record["reason"] = "solver output omitted a readable CNF or DRUP path"
            return record
        checker_command = [str(checker), str(cnf), str(drup)]
        checked = subprocess.run(checker_command, text=True, capture_output=True,
                                 timeout=seconds, check=False)
        check_path = prefix.with_suffix(".check.json")
        check_path.write_text(checked.stdout, encoding="utf-8")
        check_records = json_records(checked.stdout)
        verdict = check_records[-1] if check_records else {}
        record.update(checker_command=checker_command, checker_returncode=checked.returncode,
                      checker_file=check_path.name, checker_sha256=sha256(check_path),
                      cnf_file=cnf.name, cnf_sha256=sha256(cnf),
                      cnf_bytes=cnf.stat().st_size, drup_file=drup.name,
                      drup_sha256=sha256(drup), drup_bytes=drup.stat().st_size,
                      checker_verdict=verdict)
        if checked.returncode == 0 and verdict.get("ok") is True and verdict.get("refuted") is True:
            record["status"] = "CERTIFIED_UNSAT"
        else:
            record["reason"] = "independent DRUP checker did not verify refutation"
    except subprocess.TimeoutExpired as exc:
        record["reason"] = "external timeout; no conclusion"
        record["timeout_seconds"] = seconds
        record["partial_stdout"] = (exc.stdout or "")[-2000:]
        record["partial_stderr"] = (exc.stderr or "")[-2000:]
    except Exception as exc:  # Keep a failed proof job open and visible.
        record["reason"] = f"{type(exc).__name__}: {exc}"
    record["process_seconds"] = time.perf_counter() - started
    return record


def existing_certificate_is_valid(row: dict[str, Any], checker: Path,
                                  outdir: Path, seconds: float) -> bool:
    """Recheck retained evidence before treating a resumed job as complete."""
    if row.get("status") != "CERTIFIED_UNSAT":
        return False
    paths = []
    for file_key, hash_key in (("cnf_file", "cnf_sha256"),
                               ("drup_file", "drup_sha256")):
        name = row.get(file_key)
        if not isinstance(name, str) or Path(name).name != name:
            return False
        path = outdir / name
        if not path.is_file() or sha256(path) != row.get(hash_key):
            return False
        paths.append(path)
    try:
        checked = subprocess.run([str(checker), *(str(p) for p in paths)],
                                 text=True, capture_output=True,
                                 timeout=seconds, check=False)
    except subprocess.TimeoutExpired:
        return False
    verdicts = json_records(checked.stdout)
    return (checked.returncode == 0 and bool(verdicts)
            and verdicts[-1].get("ok") is True
            and verdicts[-1].get("refuted") is True)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--audit", type=Path, required=True,
                    help="audit.json produced by audit_skipped_budget_certificates.py")
    ap.add_argument("--synsat", type=Path, required=True)
    ap.add_argument("--checker", type=Path, required=True)
    ap.add_argument("--outdir", type=Path, required=True)
    ap.add_argument("--seconds", type=float, default=120.0,
                    help="per solver/checker process cap")
    ap.add_argument("--workers", type=int, default=4,
                    help="bounded parallel jobs; default 4")
    args = ap.parse_args()
    if args.seconds <= 0 or args.workers < 1:
        ap.error("--seconds and --workers must be positive")
    args.outdir.mkdir(parents=True, exist_ok=True)
    result_path = args.outdir / "drup-results.jsonl"
    previous: dict[tuple[str, int], dict[str, Any]] = {}
    if result_path.exists():
        for line in result_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            previous[(row["target"], int(row["budget"]))] = row
    audit = json.loads(args.audit.read_text(encoding="utf-8"))
    jobs = []
    for row in audit["per_target"]:
        for k in row["open_omissions"]:
            key = (row["target"], int(k))
            if existing_certificate_is_valid(previous.get(key, {}),
                                             args.checker.resolve(),
                                             args.outdir.resolve(), args.seconds):
                continue
            jobs.append({"target": row["target"], "truth_table": row["truth_table"],
                         "n": 4, "budget": int(k)})
    if not jobs:
        print("all reconstructed open budgets already have verified DRUP certificates")
        return
    args_file_synsat, args_file_checker = args.synsat.resolve(), args.checker.resolve()
    with result_path.open("a", encoding="utf-8") as output:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = {pool.submit(one_job, job, args_file_synsat, args_file_checker,
                                   args.outdir, args.seconds): job for job in jobs}
            done = 0
            for future in concurrent.futures.as_completed(futures):
                row = future.result()
                output.write(json.dumps(row, sort_keys=True) + "\n")
                output.flush()
                done += 1
                print(f"[{done}/{len(jobs)}] {row['target']} k={row['budget']} {row['status']}",
                      flush=True)
    rows = [json.loads(line) for line in result_path.read_text(encoding="utf-8").splitlines()
            if line.strip()]
    latest = {(r["target"], int(r["budget"])): r for r in rows}
    requested = {(r["target"], int(k)) for r in audit["per_target"] for k in r["open_omissions"]}
    summary = {"schema": "synsat-skipped-budget-drup-audit/1",
               "audit": str(args.audit), "basis": "free-NOT two-input AND/OR AIG",
               "requested_open_budgets": len(requested),
               "certified_unsat": sum(latest.get(k, {}).get("status") == "CERTIFIED_UNSAT" for k in requested),
               "open_or_failed": sum(latest.get(k, {}).get("status") != "CERTIFIED_UNSAT" for k in requested),
               "workers": args.workers, "seconds_per_process": args.seconds,
               "results_file": result_path.name}
    (args.outdir / "drup-summary.json").write_text(json.dumps(summary, indent=2) + "\n",
                                                  encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

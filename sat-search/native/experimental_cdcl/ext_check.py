"""External proof checkers against synsat's exported DRUP certificates.

Question: on the same refuted CNF, how do these compare?
  * native synsat_drup_check (forward DRUP with deletions);
  * drat-trim (backward, core-first), which also writes LRAT;
  * lrat-check on drat-trim's LRAT (conversion and checking timed separately);
  * CaDiCaL 3.1.0 solving the same CNF with --lrat, then lrat-check on its proof.

Every subprocess has a hard cap. Rows are written to OUT as JSON lines.

    python -B ext_check.py OUT_DIR
"""
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent  # expects prof_bin/ with the synsat binaries
CLI = ROOT / "prof_bin" / "synsat_synth_cli.exe"
NATIVE = ROOT / "prof_bin" / "synsat_drup_check.exe"
EXT = Path(__file__).resolve().parents[3] / "external"  # local drat-trim and cadical-3.1.0 builds
DRAT_TRIM = EXT / "drat-trim" / "drat-trim.exe"
LRAT_CHECK = EXT / "drat-trim" / "lrat-check.exe"
CADICAL = EXT / "cadical-3.1.0" / "build-msvc" / "cadical.exe"
CAP = 300

# (name, n, truth, care, budget k, mode arguments)
CASES = [
    ("f17e8-plain-k6", 4, 0x17E8, 0xFFFF, 6, ["--cubes", "0"]),
    ("xor4-plain-k8", 4, 0x6996, 0xFFFF, 8, ["--cubes", "0"]),
    ("xor4-cubes-k8", 4, 0x6996, 0xFFFF, 8, ["--cubes", "11", "--cube-depth", "2"]),
]


def run(args):
    begin = time.perf_counter()
    try:
        p = subprocess.run([str(a) for a in args], capture_output=True, text=True, timeout=CAP)
        out, code, timed_out = "\n".join((p.stdout, p.stderr)), p.returncode, False
    except subprocess.TimeoutExpired as e:
        output = (x.decode(errors="replace") if isinstance(x, bytes) else (x or "")
                  for x in (e.stdout, e.stderr))
        out, code, timed_out = "\n".join(output), None, True
    return {"seconds": round(time.perf_counter() - begin, 3), "returncode": code,
            "timed_out": timed_out, "tail": out.strip().splitlines()[-3:], "_out": out}


def verdict(step, text_ok, allow_trivial=False):
    out = step.pop("_out")
    lines = {line.strip() for line in out.splitlines()}
    # drat-trim prints a verified verdict with exit 1 on a root refutation.
    trivial = allow_trivial and step["returncode"] == 1 and "c trivial UNSAT" in lines
    step["ok"] = (step["returncode"] == 0 or trivial) and text_ok in lines
    return step


def main():
    out_dir = Path(sys.argv[1]).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    rows = out_dir / "ext_check.jsonl"
    run_dir = Path(tempfile.mkdtemp(prefix="run-", dir=out_dir))
    current = []
    for name, n, truth, care, k, mode in CASES:
        stem = run_dir / name
        row = {"case": name, "k": k, "mode": mode, "run": run_dir.name}
        current.append(row)
        export = run([CLI, "--n", n, "--tt", hex(truth), "--care", hex(care), "--start", k,
                      "--max", k, *mode, "--proof-prefix", stem])
        export.pop("_out")
        row["export"] = export
        cnf, drup = Path(f"{stem}.k{k}.cnf"), Path(f"{stem}.k{k}.drup")
        if export["returncode"] != 0 or not (cnf.is_file() and drup.is_file()):
            row["error"] = "certificate export did not complete"
            print(json.dumps(row), flush=True)
            with rows.open("a") as f:
                f.write(json.dumps(row) + "\n")
            continue
        row["cnf_bytes"], row["drup_bytes"] = cnf.stat().st_size, drup.stat().st_size
        with drup.open() as f:
            additions = deletions = 0
            for line in f:
                line = line.strip()
                if line.startswith("d "):
                    deletions += 1
                elif line:
                    additions += 1
        row["drup_lemmas"], row["drup_deletions"] = additions, deletions
        row["native"] = run([NATIVE, cnf, drup])
        row["native"].pop("_out")
        row["native"]["ok"] = row["native"]["returncode"] == 0
        lrat = Path(f"{stem}.drat-trim.lrat")
        row["drat_trim"] = verdict(run([DRAT_TRIM, cnf, drup, "-L", lrat, "-t", CAP, "-w"]),
                                   "s VERIFIED", allow_trivial=True)
        if row["drat_trim"]["ok"] and lrat.is_file():
            row["drat_trim"]["lrat_bytes"] = lrat.stat().st_size
            row["lrat_check_drat_trim"] = verdict(run([LRAT_CHECK, cnf, lrat]), "c VERIFIED")
        row["cadical_plain"] = run([CADICAL, "-q", cnf])
        row["cadical_plain"].pop("_out")
        row["cadical_plain"]["ok"] = row["cadical_plain"]["returncode"] == 20
        cad = Path(f"{stem}.cadical.lrat")
        row["cadical_lrat"] = run([CADICAL, "-q", "--lrat", "--no-binary", cnf, cad])
        row["cadical_lrat"].pop("_out")
        row["cadical_lrat"]["ok"] = row["cadical_lrat"]["returncode"] == 20
        if row["cadical_lrat"]["ok"] and cad.is_file():
            row["cadical_lrat"]["lrat_bytes"] = cad.stat().st_size
            row["lrat_check_cadical"] = verdict(run([LRAT_CHECK, cnf, cad]), "c VERIFIED")
        print(json.dumps(row), flush=True)
        with rows.open("a") as f:
            f.write(json.dumps(row) + "\n")
    # Bounded summary.
    for r in current:
        parts = [r["case"]]
        for key in ("native", "drat_trim", "lrat_check_drat_trim", "cadical_plain", "cadical_lrat", "lrat_check_cadical"):
            s = r.get(key)
            if s:
                parts.append(f"{key}={s['seconds']}s{'' if s.get('ok') else ' FAIL' if not s['timed_out'] else ' TIMEOUT'}")
        print("  ".join(parts))


if __name__ == "__main__":
    main()

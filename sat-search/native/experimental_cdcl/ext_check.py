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
        out, code, timed_out = p.stdout + p.stderr, p.returncode, False
    except subprocess.TimeoutExpired as e:
        out, code, timed_out = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or ""), None, True
    return {"seconds": round(time.perf_counter() - begin, 3), "returncode": code,
            "timed_out": timed_out, "tail": out.strip().splitlines()[-3:], "_out": out}


def verdict(step, text_ok):
    out = step.pop("_out")
    step["ok"] = (not step["timed_out"]) and text_ok in out and "NOT VERIFIED" not in out
    return step


def main():
    out_dir = Path(sys.argv[1]).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    rows = out_dir / "ext_check.jsonl"
    for name, n, truth, care, k, mode in CASES:
        stem = out_dir / name
        row = {"case": name, "k": k, "mode": mode}
        export = run([CLI, "--n", n, "--tt", hex(truth), "--care", hex(care), "--start", k,
                      "--max", k, *mode, "--check-proofs", "--proof-prefix", stem])
        export.pop("_out")
        row["export"] = export
        cnf, drup = Path(f"{stem}.k{k}.cnf"), Path(f"{stem}.k{k}.drup")
        if not (cnf.exists() and drup.exists()):
            row["error"] = "no exported certificate"
            print(json.dumps(row), flush=True)
            rows.open("a").write(json.dumps(row) + "\n")
            continue
        text = drup.read_text()
        row["cnf_bytes"], row["drup_bytes"] = cnf.stat().st_size, drup.stat().st_size
        row["drup_lemmas"] = sum(1 for l in text.splitlines() if l and not l.startswith("d"))
        row["drup_deletions"] = sum(1 for l in text.splitlines() if l.startswith("d"))
        row["native"] = run([NATIVE, cnf, drup])
        row["native"].pop("_out")
        row["native"]["ok"] = row["native"]["returncode"] == 0
        lrat = Path(f"{stem}.drat-trim.lrat")
        row["drat_trim"] = verdict(run([DRAT_TRIM, cnf, drup, "-L", lrat, "-t", CAP, "-w"]), "s VERIFIED")
        if lrat.exists():
            row["drat_trim"]["lrat_bytes"] = lrat.stat().st_size
            row["lrat_check_drat_trim"] = verdict(run([LRAT_CHECK, cnf, lrat]), "VERIFIED")
        row["cadical_plain"] = run([CADICAL, "-q", cnf])
        row["cadical_plain"].pop("_out")
        row["cadical_plain"]["ok"] = row["cadical_plain"]["returncode"] == 20
        cad = Path(f"{stem}.cadical.lrat")
        row["cadical_lrat"] = run([CADICAL, "-q", "--lrat", "--no-binary", cnf, cad])
        row["cadical_lrat"].pop("_out")
        row["cadical_lrat"]["ok"] = row["cadical_lrat"]["returncode"] == 20
        if cad.exists():
            row["cadical_lrat"]["lrat_bytes"] = cad.stat().st_size
            row["lrat_check_cadical"] = verdict(run([LRAT_CHECK, cnf, cad]), "VERIFIED")
        print(json.dumps(row), flush=True)
        with rows.open("a") as f:
            f.write(json.dumps(row) + "\n")
    # Bounded summary.
    for line in rows.read_text().splitlines():
        r = json.loads(line)
        parts = [r["case"]]
        for key in ("native", "drat_trim", "lrat_check_drat_trim", "cadical_plain", "cadical_lrat", "lrat_check_cadical"):
            s = r.get(key)
            if s:
                parts.append(f"{key}={s['seconds']}s{'' if s.get('ok') else ' FAIL' if not s['timed_out'] else ' TIMEOUT'}")
        print("  ".join(parts))


if __name__ == "__main__":
    main()

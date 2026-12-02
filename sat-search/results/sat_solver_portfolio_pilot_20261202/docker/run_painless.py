import glob
import pathlib
import subprocess
import time

root = pathlib.Path("/pilot/docker")
solver = "/pilot/docker/painless/build/release/painless_release"
instances = sorted(glob.glob("/pilot/instances/*.cnf"))
rows = []
for cnf in instances:
    name = pathlib.Path(cnf).stem
    log = root / f"painless-{name}.log"
    cmd = [
        "timeout", "-k", "5s", "70s",
        solver, "-c=4", "-solver=k", "-t=60", "-v=1", cnf
    ]
    start = time.perf_counter()
    with log.open("w", encoding="utf-8") as out:
        proc = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT)
    elapsed = time.perf_counter() - start
    text = log.read_text(encoding="utf-8", errors="replace")
    result = next((line.split()[1] for line in reversed(text.splitlines())
                   if line.startswith("s ") and len(line.split()) > 1), "NO_STATUS")
    row = f"{name}\t{proc.returncode}\t{elapsed:.3f}\t{result}"
    print(row, flush=True)
    rows.append(row)
(root / "painless-summary.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
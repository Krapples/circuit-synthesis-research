import glob
import os
import pathlib
import subprocess
import time

root = pathlib.Path("/pilot/docker")
mallob = "/pilot/docker/mallob/build-min/mallob"
instances = sorted(glob.glob("/pilot/instances/*.cnf"))
env = os.environ.copy()
env["OMPI_ALLOW_RUN_AS_ROOT"] = "1"
env["OMPI_ALLOW_RUN_AS_ROOT_CONFIRM"] = "1"
summary = []
for cnf in instances:
    name = pathlib.Path(cnf).stem
    log = root / f"mallob-{name}.log"
    model = root / f"mallob-model-{name}.txt"
    cmd = [
        "timeout", "-k", "5s", "70s",
        "mpirun", "--allow-run-as-root", "-np", "1", mallob,
        "-h=0", "-t=4", "-rpa=0", "-pph=1",
        f"-mono={cnf}", "-mono-app=SAT", "-satsolver=k",
        "-T=60", "-v=2", f"-s2f={model}"
    ]
    start = time.perf_counter()
    with log.open("w", encoding="utf-8") as out:
        proc = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, env=env)
    elapsed = time.perf_counter() - start
    text = log.read_text(encoding="utf-8", errors="replace")
    result = next((line.split()[1] for line in reversed(text.splitlines())
                   if line.startswith("s ") and len(line.split()) > 1), "NO_STATUS")
    row = f"{name}\t{proc.returncode}\t{elapsed:.3f}\t{result}"
    print(row, flush=True)
    summary.append(row)
(root / "mallob-summary.tsv").write_text("\n".join(summary) + "\n", encoding="utf-8")
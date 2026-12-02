import hashlib
import pathlib

base = pathlib.Path(__file__).resolve().parent.parent
instance_dir = base / "instances"
docker_dir = base / "docker"
checksums = {}
for line in (instance_dir / "SHA256SUMS.tsv").read_text().splitlines():
    name, digest, _header = line.split("\t", 2)
    checksums[name + ".cnf"] = digest

for name, expected_hash in checksums.items():
    actual_hash = hashlib.sha256((instance_dir / name).read_bytes()).hexdigest()
    if actual_hash != expected_hash:
        raise ValueError(f"input hash mismatch for {name}")
    print(f"INPUT_HASHED\t{name}\t{actual_hash}")

def parse_cnf(path):
    nvars = None
    clauses = []
    pending = []
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p "):
            _, kind, nv, nc = line.split()
            if kind != "cnf":
                raise ValueError(f"unexpected header in {path}: {line}")
            nvars = int(nv)
            continue
        for token in line.split():
            lit = int(token)
            if lit == 0:
                clauses.append(pending)
                pending = []
            else:
                pending.append(lit)
    if nvars is None or pending:
        raise ValueError(f"bad DIMACS structure in {path}")
    return nvars, clauses

def verify_output(cnf, output):
    nvars, clauses = parse_cnf(cnf)
    lines = output.read_text(encoding="utf-8", errors="replace").splitlines()
    status = next((line.split()[1] for line in lines
                   if line.startswith("s ") and len(line.split()) > 1), None)
    if status != "SATISFIABLE":
        raise ValueError(f"expected SATISFIABLE in {output}, got {status}")
    assignment = {}
    for line in lines:
        if line.startswith("v "):
            for token in line.split()[1:]:
                lit = int(token)
                if lit:
                    assignment[abs(lit)] = lit > 0
    if set(assignment) != set(range(1, nvars + 1)):
        raise ValueError(f"assignment coverage mismatch: {len(assignment)}/{nvars} in {output}")
    bad = [i for i, clause in enumerate(clauses, 1)
           if not any(assignment[abs(lit)] == (lit > 0) for lit in clause)]
    if bad:
        raise ValueError(f"violated clauses in {output}: {bad[:5]}")
    actual_hash = hashlib.sha256(cnf.read_bytes()).hexdigest()
    if checksums[cnf.name] != actual_hash:
        raise ValueError(f"input hash mismatch for {cnf.name}")
    return nvars, len(clauses), actual_hash

cases = [
    ("read-once-07-k4", "SAT"),
    ("hypergraph-07-at-minimum-k7", "SAT"),
    ("graph-01-at-minimum-k8", "SAT"),
    ("comparator-07-at-minimum-k8", "SAT"),
]
for solver in ("mallob", "painless"):
    for stem, _expected in cases:
        output = docker_dir / (f"mallob-model-{stem}.txt" if solver == "mallob"
                               else f"painless-{stem}.log")
        result = verify_output(instance_dir / f"{stem}.cnf", output)
        print(f"MODEL_CHECKED\t{solver}\t{stem}\t{result[0]} vars\t{result[1]} clauses\t{result[2]}")

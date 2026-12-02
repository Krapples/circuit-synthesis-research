"""Generalized partial-care gate-elimination lower bound (GE).

Model: the synsat AIG model (two-input AND-type gates, free NOTs, gates
counted). f is a partial Boolean function on n inputs with care set S; C(f) is
the fewest gates of a circuit that agrees with f on S.

Lemma (paper proved, see AUDIT_20261129.md "Generalized elimination bound"):
  (z) C(f) = 0 iff f is constant on S or equals x_i / not x_i on S.
  (g) If C(f) >= 1, a, b in S with f(a) != f(b), and D(a, b) is the set of
      inputs where a and b differ, then
          C(f) >= 1 + min_{i in D(a,b)} max_{v in {0,1}} C(f|x_i=v).
      Proof. Take a minimum circuit. It has a gate, so its output is a gate
      (an output wired to an input would make f zero-gate, and a minimum
      circuit has no unused gates). The output depends only on inputs read by
      some gate; a and b get different outputs, so a gate reads some
      i in D(a, b). Fix x_i = v, for either v: every gate reading x_i gets a
      constant fanin and becomes a constant or a wire (NOTs are free), so it can
      be removed, and the rest computes f|x_i=v on S restricted to x_i = v.
      So C(f|x_i=v) <= C(f) - 1 for both v.
  Inputs constant on S never lie in any D(a, b). Any lower bound may replace
  C(f|x_i=v) on the right (the right side is monotone), so the rule can be
  applied recursively with memoization on restrictions.

  (f) Fanout refinement (--fanout). In (g), let i be the input of D(a, b) that
      some gate reads. Every gate is AND-type up to free NOTs, so it has a
      controlling input value. Cases for i in a minimum circuit:
        - two or more gates read x_i: either value removes >= 2 gates;
        - one gate G reads x_i and G is not the output: the value c that
          controls G makes G constant, so G and each successor of G (it has
          one; a minimum circuit has no dead gates) become constants or wires:
          >= 2 gates go for x_i = c, >= 1 for x_i = 1 - c;
        - one gate G reads x_i and G is the output: then x_i = c makes the
          output constant, so f|x_i=c is constant on S (possible only then).
      Hence C(f) >= min over i in D of
          w(i) = min( max(2 + C(f|i=c), 1 + C(f|i=1-c)) for c in {0, 1},
                      1 + C(f|i=1-c) for each c with f|x_i=c constant ).
      The first case is dominated by the second, so it does not appear.

With read-set leaves the basic rule never exceeds the read-set bound (a
minimum separating set K meets D(a, b) in some i, and K minus i separates
f|x_i=v), so it gains only through exact leaves; rule (f) has no such ceiling.

Bottleneck form: with w(i) = 1 + max_v L(f|x_i=v), the best pair gives the
largest t such that some contradictory pair agrees on every input with
w(i) < t. One-hot rule (b) of onehot_bound.py is the case D = {r1, r2}, v = 0.

Bases (max with the rule at every node): the read-set bound (fewest inputs a
circuit must read, minus 1; a connected k-gate circuit reads <= k + 1 inputs)
and, optionally, synsat solver verdicts on small restrictions (solver
verdicts, not certificates).

usage:
  (add --fanout to any mode for rule (f))
  elimination_bound.py --onehot W [--rows 8 --cols 8] [--base-size S] [--cap SEC]
  elimination_bound.py --exhaustive-complete N [--cap SEC] [--workers K]
  elimination_bound.py --random-partial N [--trials T] [--seed S] [--cap SEC]
"""
import argparse
import functools
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


# A partial function is a sorted tuple of ints (assignment << 1) | value.

def make(points):
    return tuple(sorted(set((p << 1) | v for p, v in points)))


def split(f):
    return [(q >> 1, q & 1) for q in f]


def free_mask(f):
    if not f:
        return 0
    p0 = f[0] >> 1
    m = 0
    for q in f:
        m |= (q >> 1) ^ p0
    return m


def bits(m):
    i = 0
    while m:
        if m & 1:
            yield i
        m >>= 1
        i += 1


def zero_gate(f):
    if len({q & 1 for q in f}) < 2:
        return True
    for i in bits(free_mask(f)):
        lit = {((q >> (i + 1)) & 1) ^ (q & 1) for q in f}
        if len(lit) == 1:
            return True
    return False


def restrict(f, i, v):
    return tuple(q for q in f if ((q >> (i + 1)) & 1) == v)


def separates(f, keep):
    seen = {}
    for q in f:
        k = (q >> 1) & keep
        if seen.setdefault(k, q & 1) != q & 1:
            return False
    return True


def read_set_generic(f, limit=14):
    """min |K| with the projections onto K separating S0 from S1, minus 1
    (brute force over subsets of the free inputs; None if too many)."""
    if len({q & 1 for q in f}) < 2:
        return 0
    free = list(bits(free_mask(f)))
    if len(free) > limit:
        return None
    for k in range(len(free) + 1):
        for keep in itertools.combinations(free, k):
            mask = 0
            for i in keep:
                mask |= 1 << i
            if separates(f, mask):
                return max(0, k - 1)
    return len(free) - 1


def constant(f):
    return len({q & 1 for q in f}) < 2


def weight(f0, f1, l0, l1, fanout):
    """w(i) from lower bounds l0, l1 on C(f|x_i=0), C(f|x_i=1)."""
    if not fanout:
        return 1 + max(l0, l1)
    cands = [max(2 + l0, 1 + l1), max(2 + l1, 1 + l0)]
    if constant(f0):
        cands.append(1 + l1)
    if constant(f1):
        cands.append(1 + l0)
    return min(cands)


def bottleneck(f, w):
    """max over contradictory pairs of min_{i in D} w[i]."""
    for t in sorted(set(w.values()), reverse=True):
        low = 0
        for i, wi in w.items():
            if wi < t:
                low |= 1 << i
        if not separates(f, low):
            return t
    return 0


class GE:
    """Memoized recursion L(f) = 0 if zero-gate, else max(base(f), rule (g))."""

    def __init__(self, base, guard=True, fanout=False):
        self.base = base
        self.guard = guard
        self.fanout = fanout
        self.memo = {}

    def __call__(self, f):
        got = self.memo.get(f)
        if got is not None:
            return got
        if len({q & 1 for q in f}) < 2:
            value = 0
        elif self.guard and zero_gate(f):
            b = self.base(f)
            if b:
                raise AssertionError(f"base {b} on a zero-gate function {f}")
            value = 0
        else:
            w = {}
            for i in bits(free_mask(f)):
                f0, f1 = restrict(f, i, 0), restrict(f, i, 1)
                w[i] = weight(f0, f1, self(f0), self(f1), self.fanout)
            value = max(self.base(f), bottleneck(f, w))
        self.memo[f] = value
        return value


# ---------- exact minima (synsat solver verdicts) ----------

def project(f):
    """Renumber the free inputs 0..m-1; returns (m, projected function)."""
    free = list(bits(free_mask(f)))
    out = []
    for p, v in split(f):
        q = 0
        for j, i in enumerate(free):
            q |= ((p >> i) & 1) << j
        out.append((q, v))
    return len(free), make(out)


def run_exact(cli, f, cap, max_budget=40):
    """(lower bound, exact?) for C(f) from synsat on the projected table."""
    if len({q & 1 for q in f}) < 2:
        return 0, True
    m, g = project(f)
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as fh:
        for p, v in split(g):
            fh.write(f"{p} {v}\n")
        path = fh.name
    lower = 0
    timed_out = False
    try:
        proc = subprocess.run([cli, "--n", str(max(m, 1)), "--table-file", path, "--start", "0",
                               "--max", str(max_budget)], capture_output=True, text=True, timeout=cap)
        if proc.returncode not in (0, 1):  # 1 means the synthesis query was undecided
            proc.check_returncode()
        out = proc.stdout
    except subprocess.TimeoutExpired as e:
        timed_out = True
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
    finally:
        os.unlink(path)
    lines = out.splitlines()
    if timed_out and not out.endswith("\n"):
        lines = lines[:-1]  # A killed process may leave a partial JSON record.
    for line in lines:
        if not line.startswith("{"):
            continue
        rec = json.loads(line)
        if rec.get("status") == "UNSAT" and "k" in rec:
            lower = max(lower, rec["k"] + 1)
        if rec.get("final") == "SAT":
            return rec["steps"], True
    return lower, False


def cache_key(k):
    m, g = k
    return f"{m}:" + ",".join(map(str, g))


class Exact:
    """Solver verdicts memoized on the projected table; --exact-cache keeps them
    across runs (same CLI binary assumed), so measured instances are not re-run."""

    def __init__(self, cli, cap, workers, cache=None):
        self.cli, self.cap, self.workers, self.cache = cli, cap, workers, cache
        self.memo = {}
        self.loaded = {}
        if cache and os.path.exists(cache):
            with open(cache) as fh:
                self.loaded = {k: tuple(v) for k, v in json.load(fh).items()}

    def lookup(self, k):
        got = self.loaded.get(cache_key(k))
        if got is not None and (got[1] or got[2] >= self.cap):  # exact, or timed out at >= this cap
            self.memo[k] = (got[0], got[1])
            return True
        return False

    def save(self):
        if not self.cache:
            return
        data = dict(self.loaded)
        for k, (lower, ok) in self.memo.items():
            old = data.get(cache_key(k))
            if old is None or ok or old[2] < self.cap:
                data[cache_key(k)] = [lower, ok, self.cap]
        with open(self.cache, "w") as fh:
            json.dump(data, fh)

    def key(self, f):
        return project(f)

    def solve_all(self, fs):
        todo = [kf for kf in {self.key(f): f for f in fs}.items()
                if kf[0] not in self.memo and not self.lookup(kf[0])]
        with ThreadPoolExecutor(self.workers) as pool:
            for done, ((k, _), res) in enumerate(
                    zip(todo, pool.map(lambda kf: run_exact(self.cli, kf[1], self.cap), todo)), 1):
                self.memo[k] = res
                if done % 25 == 0:
                    self.save()
                    print(f"exact {done}/{len(todo)}", file=sys.stderr, flush=True)
        self.save()

    def __call__(self, f):
        k = self.key(f)
        if k not in self.memo and not self.lookup(k):
            self.memo[k] = run_exact(self.cli, f, self.cap)
        return self.memo[k]


# ---------- validation ----------

def npn_classes(n):
    """One representative per NPN class of complete n-input functions."""
    size = 1 << n
    full = (1 << size) - 1
    transforms = []
    for perm in itertools.permutations(range(n)):
        for neg in range(size):
            idx = []
            for x in range(size):
                y = x ^ neg
                z = 0
                for j in range(n):
                    z |= ((y >> j) & 1) << perm[j]
                idx.append(z)
            transforms.append(idx)
    try:
        import numpy as np
        tables = np.arange(1 << size, dtype=np.int64)
        tbits = (tables[:, None] >> np.arange(size)) & 1
        weights = (1 << np.arange(size)).astype(np.int64)
        canon = np.minimum(tables, full - tables)
        for idx in transforms:
            t = (tbits[:, idx] * weights).sum(1)
            canon = np.minimum(canon, np.minimum(t, full - t))
        reps = sorted(set(int(c) for c in canon))
    except ImportError:
        reps = sorted({min(min(t, full - t) for t in (
            sum(((tt >> idx[x]) & 1) << x for x in range(size)) for idx in transforms))
            for tt in range(1 << size)})
    return reps


def complete(n, tt):
    return make((x, (tt >> x) & 1) for x in range(1 << n))


def check_function(f, exact, ge, rs_base, stats, label, fanout=False):
    """Checks (z), rule (g) with exact restriction minima, and the recursive
    bound against the exact minimum of f. Returns a row for the log."""
    full, ok = exact(f)
    row = {"f": label, "exact": full, "exact_ok": ok}
    bad = []
    zg = zero_gate(f)
    if ok and zg != (full == 0):
        bad.append(("zero_gate", zg, full))
    bound = ge(f)
    row["ge"] = bound
    row["read_set"] = rs_base(f)
    if bound > full:
        bad.append(("recursion", bound, full) if ok else ("recursion_vs_lower", bound, full))
    if not zg:
        w, rule_ok = {}, True
        for i in bits(free_mask(f)):
            subs = [exact(restrict(f, i, v)) for v in (0, 1)]
            rule_ok &= all(s[1] for s in subs)
            w[i] = weight(f, i, subs[0][0], subs[1][0], fanout)
        rule = bottleneck(f, w)
        row["rule_exact"] = rule
        if rule_ok and ok and rule > full:
            bad.append(("rule_g", rule, full))
        stats["rule_checked"] += rule_ok and ok
    stats["functions"] += 1
    stats["timeouts"] += not ok
    stats["zero_gate"] += zg
    if ok:
        gap = full - bound
        stats["gap"][gap] = stats["gap"].get(gap, 0) + 1
        stats["ge_beats_read_set"] += bound > row["read_set"]
    if bad:
        stats["violations"] += len(bad)
        row["violations"] = bad
        print("VIOLATION", json.dumps(row), flush=True)
    return row


def new_stats():
    return dict(functions=0, timeouts=0, zero_gate=0, rule_checked=0, violations=0,
                ge_beats_read_set=0, gap={})


def all_restrictions(f):
    seen, stack = set(), [f]
    while stack:
        g = stack.pop()
        if g in seen:
            continue
        seen.add(g)
        for i in bits(free_mask(g)):
            for v in (0, 1):
                stack.append(restrict(g, i, v))
    return seen


def exhaustive_complete(cli, n, cap, workers, out, fanout=False, cache=None):
    reps = npn_classes(n)
    fs = [complete(n, tt) for tt in reps]
    exact = Exact(cli, cap, workers, cache)
    pool = set()
    for f in fs:
        pool |= all_restrictions(f)
    begin = time.time()
    exact.solve_all(pool)
    stats = new_stats()
    rs = lambda f: read_set_generic(f)  # noqa: E731
    ge = GE(rs, fanout=fanout)
    for tt, f in zip(reps, fs):
        row = check_function(f, exact, ge, rs, stats, hex(tt), fanout)
        if out:
            out.write(json.dumps(row) + "\n")
    stats.update(fanout=fanout, n=n, classes=len(reps), exact_instances=len(exact.memo),
                 seconds=round(time.time() - begin, 1))
    return stats


def random_partial(cli, n, trials, seed, cap, workers, out, fanout=False, cache=None):
    rng = random.Random(seed)
    fs = []
    for _ in range(trials):
        density = rng.choice((0.25, 0.5, 0.75))
        pts = [(x, rng.randrange(2)) for x in range(1 << n) if rng.random() < density]
        fs.append(make(pts))
    exact = Exact(cli, cap, workers, cache)
    pool = set()
    for f in fs:
        pool.add(f)
        for i in bits(free_mask(f)):
            for v in (0, 1):
                pool.add(restrict(f, i, v))
    begin = time.time()
    exact.solve_all(pool)
    stats = new_stats()
    rs = lambda f: read_set_generic(f)  # noqa: E731
    ge = GE(rs, fanout=fanout)
    for k, f in enumerate(fs):
        row = check_function(f, exact, ge, rs, stats, f"trial{k}", fanout)
        if out:
            out.write(json.dumps(row) + "\n")
    stats.update(fanout=fanout, n=n, trials=trials, seed=seed, exact_instances=len(exact.memo),
                 seconds=round(time.time() - begin, 1))
    return stats


# ---------- one-hot matrices ----------

def onehot(cli, word, R, C, base_size, cap, fanout=False):
    import onehot_bound as oh
    M = [[(word >> (C * r + c)) & 1 for c in range(C)] for r in range(R)]
    f = make(((1 << r) | (1 << (R + c)), M[r][c]) for r in range(R) for c in range(C))
    solved = {}

    def rows_cols(g):
        rows = sorted({r for r in range(R) if any((q >> (r + 1)) & 1 for q in g)})
        cols = sorted({c for c in range(C) if any((q >> (R + c + 1)) & 1 for q in g)})
        return rows, cols

    def base(g):
        rows, cols = rows_cols(g)
        b = oh.read_set_bound(M, rows, cols)
        if len(rows) + len(cols) <= base_size:
            key = oh.canonical(M, rows, cols)
            if key not in solved:
                solved[key] = oh.run_exact(cli, M, rows, cols, cap)[0]
            b = max(b, solved[key])
        return b

    begin = time.time()
    ge = GE(base, fanout=fanout)
    bound = ge(f)
    return {"lower_bound": bound, "fanout": fanout, "base_size": base_size, "sat_instances": len(solved),
            "memo_nodes": len(ge.memo), "seconds": round(time.time() - begin, 1),
            "grade": "solver verdicts + paper lemma"}


def main():
    ap = argparse.ArgumentParser()
    default_cli = os.path.join(os.path.dirname(HERE), "build", "Release", "synsat_synth_cli.exe")
    ap.add_argument("--cli", default=os.environ.get("SYNSAT_CLI", default_cli))
    ap.add_argument("--cap", type=float, default=60.0, help="seconds per exact instance")
    ap.add_argument("--workers", type=int, default=2, help="parallel exact instances (each may use threads)")
    ap.add_argument("--out", help="JSONL rows per checked function")
    ap.add_argument("--exhaustive-complete", type=int, metavar="N")
    ap.add_argument("--random-partial", type=int, metavar="N")
    ap.add_argument("--trials", type=int, default=100)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--onehot", type=int, metavar="WORD")
    ap.add_argument("--rows", type=int, default=8)
    ap.add_argument("--cols", type=int, default=8)
    ap.add_argument("--base-size", type=int, default=6)
    ap.add_argument("--fanout", action="store_true", help="use the fanout refinement (f)")
    ap.add_argument("--exact-cache", help="JSON file of solver verdicts reused across runs")
    a = ap.parse_args()
    out = open(a.out, "a") if a.out else None
    if a.onehot is not None:
        print(json.dumps(onehot(a.cli, a.onehot, a.rows, a.cols, a.base_size, a.cap, a.fanout)))
        return
    if a.exhaustive_complete:
        stats = exhaustive_complete(a.cli, a.exhaustive_complete, a.cap, a.workers, out, a.fanout, a.exact_cache)
    elif a.random_partial:
        stats = random_partial(a.cli, a.random_partial, a.trials, a.seed, a.cap, a.workers, out, a.fanout, a.exact_cache)
    else:
        ap.error("pick a mode")
    stats["gap"] = dict(sorted(stats["gap"].items()))
    print(json.dumps(stats), flush=True)
    sys.exit(1 if stats["violations"] else 0)


if __name__ == "__main__":
    main()

"""Lower bounds for one-hot matrix promise problems by gate elimination.

Problem: an R x C 0/1 matrix M. Inputs are one per row and one per column; the
cared inputs set exactly one row input r and one column input c, with value M[r][c].
Model: the synsat AIG model (two-input AND-type gates, free NOTs, gates counted).

Lemma (paper proved, see AUDIT_20261129.md "One-hot elimination"):
  (a) C(M) >= C(M') for every submatrix M' (set the removed inputs to 0;
      the remaining promise rows are untouched).
  (z) C(M) = 0 iff M is a zero-gate function on the promise: a constant, or
      x_i / not x_i for one row or column input i (zero_gate below).
  (b) If C(M) >= 1 and rows r1, r2 have different patterns, then
      C(M) >= 1 + min(C(M - r1), C(M - r2)).
      A minimum circuit with a gate has a gate as its output, so an input that
      no gate reads never reaches the output. A circuit in which no gate reads
      x_r outputs the same value at (r, c) as at the non-promise input with only
      column c set, so all such rows share one pattern; one of r1, r2 is read by
      a gate, and setting it to 0 removes every gate reading it (its readers
      become wires or constants; NOTs are free).
      The premise C(M) >= 1 is needed: f = x_r1 reads r1 with no gate at all
      (M = [[1], [0]]: rows differ, C = 0). Without it the recursion is unsound.
  The same holds for columns, and C(M) = C(M^T).
Bases: the read-set bound and synsat solver verdicts on small submatrices
(solver verdicts, not certificates).

usage:
  onehot_bound.py --word W [--rows 8 --cols 8] [--base-size S] [--cap SEC] [--cli PATH]
  onehot_bound.py --selftest [--cli PATH]     # check lemma (b) on random small matrices
  onehot_bound.py --exhaustive 3x4 [--cli PATH]  # every matrix up to 3 x 4, all submatrices
"""
import argparse, functools, itertools, json, os, random, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def run_exact(cli, M, rows, cols, cap, max_budget=40):
    """Solver lower bound (and exact value when a witness is found) for M[rows][cols]."""
    n = len(rows) + len(cols)
    vals = [M[r][c] for r in rows for c in cols]
    if not vals or min(vals) == max(vals):
        return 0, True
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        for i, r in enumerate(rows):
            for j, c in enumerate(cols):
                f.write(f"{(1 << i) | (1 << (len(rows) + j))} {M[r][c]}\n")
        path = f.name
    lower, exact = 0, False
    try:
        p = subprocess.run([cli, "--n", str(n), "--table-file", path, "--start", "0",
                            "--max", str(max_budget)], capture_output=True, text=True, timeout=cap)
        out = p.stdout
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
    finally:
        os.unlink(path)
    for line in out.splitlines():
        if not line.startswith("{"):
            continue
        rec = json.loads(line)
        if rec.get("status") == "UNSAT" and "k" in rec:
            lower = max(lower, rec["k"] + 1)
        if rec.get("final") == "SAT":
            return rec["steps"], True
    return lower, exact


def read_set_bound(M, rows, cols):
    """Closed form of read_set_brute for one-hot promises. Points (r,c), (r',c')
    get the same projection iff they differ only in unread inputs, so a read set
    separates iff unread rows share one pattern and unread columns share one
    pattern (then the unread block is constant). Hence the minimum read set is
    |rows| + |cols| - (largest identical-row class) - (largest identical-column class)."""
    rows, cols = list(rows), list(cols)
    vals = {M[r][c] for r in rows for c in cols}
    if len(vals) < 2:
        return 0
    rcls, ccls = {}, {}
    for r in rows:
        k = tuple(M[r][c] for c in cols); rcls[k] = rcls.get(k, 0) + 1
    for c in cols:
        k = tuple(M[r][c] for r in rows); ccls[k] = ccls.get(k, 0) + 1
    return max(0, len(rows) + len(cols) - max(rcls.values()) - max(ccls.values()) - 1)


def read_set_brute(M, rows, cols):
    """min inputs separating cared 0- and 1-rows, minus 1 (exact by brute force)."""
    labels = [("r", r) for r in rows] + [("c", c) for c in cols]
    pts = [({("r", r), ("c", c)}, M[r][c]) for r in rows for c in cols]
    if len({v for _, v in pts}) < 2:
        return 0
    for k in range(len(labels) + 1):
        for keep in itertools.combinations(labels, k):
            ks = set(keep)
            zero = {frozenset(s & ks) for s, v in pts if v == 0}
            if all(frozenset(s & ks) not in zero for s, v in pts if v == 1):
                return max(0, k - 1)
    return len(labels) - 1


def zero_gate(M, rows, cols):
    """C(M[rows][cols]) == 0: the cared function is a constant or a (complemented)
    input on the promise. Row input x_r is 1 exactly on the points of row r."""
    rows, cols = list(rows), list(cols)
    vals = {M[r][c] for r in rows for c in cols}
    if len(vals) < 2:
        return True
    for r0 in rows:
        on = M[r0][cols[0]]
        if all(M[r][c] == (on if r == r0 else 1 - on) for r in rows for c in cols):
            return True
    for c0 in cols:
        on = M[rows[0]][c0]
        if all(M[r][c] == (on if c == c0 else 1 - on) for r in rows for c in cols):
            return True
    return False


def canonical(M, rows, cols):
    """Exact symmetry key when the shorter axis has at most seven entries."""
    best = None
    for A, B, get in ((rows, cols, lambda a, b: M[a][b]), (cols, rows, lambda a, b: M[b][a])):
        # The dimensions prefix the key, so only the shorter axis needs
        # permutation. For large squares/rectangles, identity and sorted
        # columns still give a sound cache hit, but may miss row permutations.
        if len(A) > len(B):
            continue
        orders = itertools.permutations(A) if len(A) <= 7 else (A,)
        for perm in orders:
            colvecs = tuple(sorted(tuple(get(a, b) for a in perm) for b in B))
            key = (len(A), len(B), colvecs)
            if best is None or key < best:
                best = key
    return best


def lemma_bound(M, R, C, base, zero_gate_guard=True):
    """L(rows, cols) = 0 on zero-gate submatrices (z); otherwise
    max(base, lemma (b) over distinct-pattern row/column pairs).
    zero_gate_guard=False reproduces the old, unsound recursion (tests only)."""
    @functools.lru_cache(maxsize=None)
    def L(rows, cols):
        b = base(rows, cols)
        if zero_gate_guard and zero_gate(M, rows, cols):
            if b != 0:
                raise AssertionError(f"base {b} on a zero-gate submatrix {sorted(rows)} {sorted(cols)}")
            return 0
        for axis in (0, 1):
            items = rows if axis == 0 else cols
            pat = {x: tuple(M[x][c] for c in cols) if axis == 0 else tuple(M[r][x] for r in rows)
                   for x in items}
            for x1, x2 in itertools.combinations(items, 2):
                if pat[x1] == pat[x2]:
                    continue
                if axis == 0:
                    v = 1 + min(L(rows - {x1}, cols), L(rows - {x2}, cols))
                else:
                    v = 1 + min(L(rows, cols - {x1}), L(rows, cols - {x2}))
                b = max(b, v)
        return b
    return L(frozenset(R), frozenset(C))


def selftest(cli, trials, cap):
    rnd = random.Random(1)
    bad = 0
    for t in range(trials):
        nr, nc = rnd.choice([(2, 3), (3, 3), (3, 4)])
        M = [[rnd.randint(0, 1) for _ in range(nc)] for _ in range(nr)]
        exact = {}

        def ex(rows, cols):
            key = (tuple(sorted(rows)), tuple(sorted(cols)))
            if key not in exact:
                v, ok = run_exact(cli, M, key[0], key[1], cap)
                exact[key] = v if ok else None
            return exact[key]
        full = ex(range(nr), range(nc))
        if full is None:
            print("trial", t, "timeout, skipped"); continue
        rs = read_set_bound(M, range(nr), range(nc))
        if rs != read_set_brute(M, range(nr), range(nc)):
            print("READ-SET CLOSED FORM MISMATCH", M); bad += 1
        if rs > full:
            print("READ-SET VIOLATION", M, rs, full); bad += 1
        if zero_gate(M, range(nr), range(nc)) != (full == 0):
            print("ZERO-GATE MISMATCH", M, full); bad += 1
        for axis in (0, 1) if full >= 1 else ():
            items = range(nr) if axis == 0 else range(nc)
            for x1, x2 in itertools.combinations(items, 2):
                p1 = [M[x1][c] for c in range(nc)] if axis == 0 else [M[r][x1] for r in range(nr)]
                p2 = [M[x2][c] for c in range(nc)] if axis == 0 else [M[r][x2] for r in range(nr)]
                if p1 == p2:
                    continue
                subs = []
                for x in (x1, x2):
                    rows = [r for r in range(nr) if axis == 1 or r != x]
                    cols = [c for c in range(nc) if axis == 0 or c != x]
                    subs.append(ex(rows, cols))
                if None in subs:
                    continue
                if full < 1 + min(subs):
                    print("LEMMA VIOLATION", M, axis, x1, x2, full, subs); bad += 1
        print("trial", t, M, "C =", full, "read-set =", rs, flush=True)
    print("selftest violations:", bad)
    return bad


def exhaustive(cli, max_rows, max_cols, cap):
    """Every 0/1 matrix with 1 <= rows <= max_rows, 1 <= cols <= max_cols (up to
    permutation and transposition), against exact synsat minima of the matrix
    and of every submatrix the rules touch. Checks (z), (b) with its premise,
    the read-set bound, and the guarded recursion with the read-set base; counts
    where the old unguarded rule and recursion overshoot the exact minimum."""
    exact = {}

    def ex(M, rows, cols):
        key = canonical(M, list(rows), list(cols))
        if key not in exact:
            v, ok = run_exact(cli, M, list(rows), list(cols), cap)
            exact[key] = v if ok else None
        return exact[key]

    stats = dict(matrices=0, timeouts=0, zero_gate=0, pairs=0, violations=0,
                 old_rule_overshoots=0, old_recursion_overshoots=0)
    seen = set()
    for nr in range(1, max_rows + 1):
        for nc in range(1, max_cols + 1):
            for word in range(1 << (nr * nc)):
                M = [[(word >> (nc * r + c)) & 1 for c in range(nc)] for r in range(nr)]
                R, C = range(nr), range(nc)
                key = canonical(M, list(R), list(C))
                if key in seen:
                    continue
                seen.add(key)
                full = ex(M, R, C)
                stats["matrices"] += 1
                if full is None:
                    stats["timeouts"] += 1
                    continue
                zg = zero_gate(M, R, C)
                stats["zero_gate"] += zg
                bad = []
                if zg != (full == 0):
                    bad.append(("zero_gate", zg, full))
                if read_set_bound(M, R, C) > full:
                    bad.append(("read_set", read_set_bound(M, R, C), full))
                for axis, items in ((0, R), (1, C)):
                    pat = {x: tuple(M[x][c] for c in C) if axis == 0 else
                           tuple(M[r][x] for r in R) for x in items}
                    for x1, x2 in itertools.combinations(items, 2):
                        if pat[x1] == pat[x2]:
                            continue
                        subs = [ex(M, [r for r in R if axis or r != x],
                                   [c for c in C if not axis or c != x]) for x in (x1, x2)]
                        if None in subs:
                            continue
                        stats["pairs"] += 1
                        if full < 1 + min(subs):
                            if full >= 1:
                                bad.append(("rule_b", axis, x1, x2, full, subs))
                            else:
                                stats["old_rule_overshoots"] += 1
                read_set = lambda rs, cs: read_set_bound(M, sorted(rs), sorted(cs))  # noqa: E731
                guarded = lemma_bound(M, R, C, read_set)
                if guarded > full:
                    bad.append(("recursion", guarded, full))
                stats["old_recursion_overshoots"] += \
                    lemma_bound(M, R, C, read_set, zero_gate_guard=False) > full
                if bad:
                    stats["violations"] += len(bad)
                    print("VIOLATION", M, bad, flush=True)
        print(json.dumps({"through_rows": nr, "max_cols": max_cols, **stats}), flush=True)
    return stats


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--word", type=int)
    ap.add_argument("--rows", type=int, default=8)
    ap.add_argument("--cols", type=int, default=8)
    ap.add_argument("--base-size", type=int, default=6, help="exact SAT for |rows|+|cols| <= S")
    ap.add_argument("--cap", type=float, default=10.0, help="seconds per SAT base instance")
    default_cli = os.path.join(os.path.dirname(HERE), "build", "Release", "synsat_synth_cli.exe")
    ap.add_argument("--cli", default=os.environ.get("SYNSAT_CLI", default_cli))
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--trials", type=int, default=12)
    ap.add_argument("--exhaustive", help="RxC: every matrix up to R rows and C columns")
    a = ap.parse_args()
    if a.exhaustive:
        R, C = map(int, a.exhaustive.lower().split("x"))
        sys.exit(1 if exhaustive(a.cli, R, C, a.cap)["violations"] else 0)
    if a.selftest:
        sys.exit(1 if selftest(a.cli, a.trials, a.cap) else 0)
    M = [[(a.word >> (a.cols * r + c)) & 1 for c in range(a.cols)] for r in range(a.rows)]
    solved = {}

    def base(rows, cols):
        b = read_set_bound(M, sorted(rows), sorted(cols))
        if len(rows) + len(cols) <= a.base_size:
            key = canonical(M, sorted(rows), sorted(cols))
            if key not in solved:
                solved[key] = run_exact(a.cli, M, sorted(rows), sorted(cols), a.cap)[0]
            b = max(b, solved[key])
        return b
    bound = lemma_bound(M, range(a.rows), range(a.cols), base)
    print(json.dumps({"lower_bound": bound, "base_size": a.base_size,
                      "sat_instances": len(solved), "grade": "solver verdicts + paper lemma"}))


if __name__ == "__main__":
    main()

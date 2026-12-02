# SynSat mathematical lower bounds and native C++ optimization

Drop-in source update for `sat-search/native/experimental_cdcl/` from
`SynSat-CPP-Results-20261129.zip`. The historical timing report is retained
unchanged as a reference, not a report of the new implementation.

## Build (C++17)

From this directory:

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --config Release
python tests/test_math_optimizations.py build/synsat_synth_cli
```

On Windows with a multi-config Visual Studio generator use
`build/Release/synsat_synth_cli.exe` for the test and examples. All source,
headers and CMake files required by the native targets are included. No
external SAT library or Python dependency beyond the standard library is
needed for these tests.

## Key result

```
synsat_synth_cli --n 5 --tt 0x887939a6 --bound-only
# {"lower_bound":9,"archived_bounds_enabled":false}

synsat_synth_cli --n 5 --tt 0x887939a6 --start 4 --max 8 --complexity-bounds
# {"mathematical_lower_bound":9,"archived_bounds_enabled":false,"first_budget":9}
# {"final":"UNSAT_WITHIN_RANGE","start":4,"max":8}
```

The safe bound excludes the entire four-through-eight-gate range with no SAT
calls. Local Linux Release median process wall time was 0.00183 s (7 launches).
This is a mathematical exclusion, **not** a DRUP proof of a generated CNF.
The ten-gate bound can be selected explicitly:

```
synsat_synth_cli --n 5 --tt 0x887939a6 --bound-only --trust-archived-bounds
# {"lower_bound":10,"archived_bounds_enabled":true}
```

This second result is conditional on historical, unverified UNSAT verdicts.
It is not an independently certified ten-gate lower bound. In particular the
archive's four-input `0x0679` (NPN equivalent to cofactor `0xA629`) has a
corroborated lower bound of nine in the historical data. Its eight-gate
UNSAT proof was not supplied. The conditional mode is deliberately disabled
unless explicitly requested. Median wall time in that mode was 0.00437 s.
Neither bound proves that a circuit of size nine or ten exists.

## Recommended research configuration

```
synsat_synth_cli --n 5 --tt 0x887939a6 --start 4 --max 12 --complexity-bounds --cofactor-reader-caps --reader-subsets 2 --recursive-gate-elimination --elimination-max-slack 2 --single-reader-constraints --essential-input-coverage --prune-output-canalization --truth-table-ops --prefix-colex --blocking-literals --full-noreapply
```

This is a candidate configuration, not an established fastest setting.
Use an external resource limit for hard targets. `--start` must still be a
sound lower bound: the solver cannot validate an arbitrarily high supplied
start. The new lower bound can raise, but never lower, that start.

| Flag | Function |
|---|---|
| `--complexity-bounds` | Safe enumeration-backed lower bounds; skip impossible budgets and strengthen enabled reader caps. |
| `--bound-only` | Compute the bound without performing synthesis; does not require start/max. |
| `--trust-archived-bounds` | Also use historical corroborated Percy verdicts. Prints a warning; conditional minimum claims. |
| `--cofactor-reader-caps --reader-subsets N` | Limit distinct gates reading any restricted input subset. Stronger bounds used with complexity mode. |
| `--recursive-gate-elimination` | Enables safe complexity mode and symbolic constant-elimination constraints. |
| `--elimination-max-slack N` | Only encode restriction-specific elimination when `k-L <= N` (default 2). |
| `--single-reader-constraints` | Exclude sole-reader PI pair choices inconsistent with target dependencies. |
| `--signed-paths` | Factored positive/negative dependency reachability encoding. |
| `--prune-output-canalization` | Fix impossible selectors false; preserve original prefix colex. |
| `--filter-fences` | Apply generalized higher-level fanin-slot inequalities. |

### Additional Windows workspace measurement (2026-11-29)

After integrating this package, the Release executable returned the safe bound
9 for `0x887939a6` in seven process launches. The median process wall time was
0.009870 s (individual times: 0.010858, 0.009784, 0.008621, 0.009870,
0.049258, 0.010837, 0.009445 s). A separate `--start 4 --max 8
--complexity-bounds` run reported `first_budget: 9` and returned
`UNSAT_WITHIN_RANGE` in 0.009221 s without invoking SAT. These are local
Windows process timings, not directly comparable with the Linux timings above
or Percy measurements.

### Percy comparison (same target and budgets)

On the same Windows workspace, Percy CEGAR + Satoko and SynSat's safe
complexity-bound mode were run concurrently on `0x887939a6`, with a 60-second
cap and the requested 10-second peer grace. For k=4..7, both completed:
Percy returned UNSAT at each budget in 2.137 s total; SynSat proved the range
excluded in 0.057 s with zero SAT calls (about 37.5x lower process wall time
in this run). Percy used 36 incremental SAT calls. The timings include
concurrent-run contention, and the methods differ: SynSat applies a sound
mathematical lower bound, while Percy solves the per-budget instances.

For k=4..8, SynSat excluded the range in 0.057 s. Percy completed k=4..7,
then was stopped during k=8 after the 10-second peer grace; its correct overall
status is UNKNOWN. A previous full Percy run completed k=4..8 in 48.094 s,
but that is a separate run and not a matched paired measurement. The new run
records were written under `sat-search/results/synsat_math_percy_20261129/`, but that directory
is absent from this checkout. The timings above are preserved as historical report values; the
underlying raw run cannot be replayed here.

At exactly k=9, SynSat's recommended mathematical configuration returned
UNSAT in 0.159 s process wall time (0.100 s solver time; 3,263 conflicts,
7,655 decisions, 620,639 propagations; 1,518 variables and 24,245 clauses).
Percy was stopped as UNKNOWN after the 10-second peer grace, without a final
k=9 result. A separate proof-export run generated a DRUP proof for the exact
SynSat CNF, and DRAT-trim returned `s VERIFIED` in 0.117 s. This proves that
augmented CNF is UNSAT; circuit exclusion remains conditional on the soundness
of the added mathematical constraints and synthesis encoding. No 10-gate
witness was found, so the exact minimum remains open.

The next exact-budget query, k=10, used the same target, seed, and
configuration under a 30-second per-budget wall cap. It had not returned a
budget result at 30.021 s and was stopped as UNKNOWN. Thus k=9 is the highest
budget completed within 30 seconds in this run; k=10 is unresolved, not UNSAT.
The run log and progress record were written under
`sat-search/results/synsat_math_percy_20261129/k_scaling/`, but that directory is absent from this
checkout. The timeout remains a historical UNKNOWN result; its raw log is unavailable for replay.

For a direct k=10 baseline, Percy was also run alone for 30 s on the same
instance and returned no budget result (UNKNOWN). A 12-seed SynSat k=10 sweep
likewise produced no completed budget result: seed 0 reached its 30 s cap,
then the other 11 workers were stopped after the 10 s peer grace. These
parallel runs share CPU resources and are robustness checks, not individual
runtime estimates. Neither solver emitted intermediate counters before its
budget completed, so the cause of the k=10 stall is still undiagnosed.

New mathematical options are selectable to preserve apples-to-apples
benchmarking with old runs. The minimization scratch optimization and live
learned-clause list are always active, with minimization still disableable
using the existing flag.

## Mathematical justification

The cost model is free NOT with two-input AND/OR gates. The normalized
operator set is AND, AND-NOT, NOT-AND and OR. Every circuit can be phase
normalized so each intermediate signal is zero on the all-zero input;
complementation costs no gates. Constants and duplicate/complementary
signals can be substituted away in a minimum circuit.

1. The independent enumerators search sets of normalized available signals.
   At each step they try every unordered pair of distinct available signals
   and all four normalized operators. Duplicate/constant outputs can be
   discarded because they add no capability to subsequent gates. Two
   prefixes with the same set of available functions have identical possible
   future functions. Thus deduplicating their sets at equal gate count
   preserves minimum-size reachability. The three-input enumerator reaches
   all 128 normalized tables through six gates. The four-input enumerator
   exhausts every reachable normalized signal through six gates; a remaining
   table entry of 7 means >=7, not necessarily exactly 7.
2. For a nontrivial function and an essential input i, fixing i removes at
   least one direct reader, so C(f) >= 1+max(C(f_i0),C(f_i1)). A separate
   zero-gate completion check is mandatory before using this inequality.
3. If both cofactors are nonconstant, then either i has at least two direct
   readers (both eliminated under each restriction) or its unique reader
   is not the output gate. That reader becomes constant under one controlling
   value of i, eliminating at least one successor too. Consequently
   C(f) >= 2+min(C(f_i0),C(f_i1)).
4. For any restriction fixing a subset S, E distinct eliminated gates leave
   an implementation with at most k-E gates. Hence E+L(f|S)<=k. Counting only
   direct readers or only structurally guaranteed constant simplifications
   weakens but does not invalidate the bound. The recursive CNF encodes
   forward implications: a selected constant operand forces a gate to be
   eliminable; a controlling constant or two constant operands force a
   known output constant. It counts each eliminated gate once. The encoding
   does not yet track alias identities or every semantic simplification.
5. A sole reader combining primary inputs i and j has a controlling value
   of j that destroys all information about i. If the specified target
   requires i under both values of j, that choice requires another reader.
6. A noncanalizing input cannot feed the output gate, since every allowed
   operator has a controlling value for each input. Root-false unit clauses
   preserve the original fanin ranks and prefix-colex encoding.
7. Binate inputs require both positive and negative paths to the output.
   The factored path clauses compute reachability using selected fanin
   positions and operator polarity; a path sign is not a guarantee of
   sensitivity, only a necessary structural condition.
8. A fence level with a gates and m higher gates requires a <= m+1:
   the higher gates have 2m incoming slots, at least m-1 of which connect
   the higher gates into the output cone. This is a necessary condition.

For partial care, essentiality and nonconstant cofactors use witnessed cared
rows only. Small exact lookup minimizes over compatible completions; the
four-input table uses up to 256 completions, then falls back to restriction
bounds for larger don't-care sets. Above six API inputs, the recursive
lookup falls back to support bounds to avoid unbounded enumeration.

The optional archived table is populated only from contiguous UNSAT prefixes
starting at the full-support lower bound 3, corroborated across at least two
Percy backend names. It cross-checks against recorded verified SAT sizes.
NPN expansion preserves cost in this basis. Corroboration is not equivalent
to a checked proof or formal verification. The source JSONL SHA256 is in
`archived_bounds.hpp`; `tools/import_archived_bounds.py` regenerates the table
from the previous ZIP or a JSONL file.

## Native solver improvements

- Recursive clause minimization uses reusable per-variable membership and
  timestamp buffers rather than allocating two vectors and clearing one per
  candidate. The binary pass uses constant-time signed membership lookup.
- Both minimization passes compact in place, preserving candidate order and
  clearing removed membership marks immediately.
- Database reduction visits live long learned clauses rather than all clauses
  ever allocated. Clause literals are stored in one contiguous `literal_arena_`
  and descriptors carry offsets and sizes. Database collection compacts both
  arrays, remaps reason references and live learned IDs, and rebuilds long and
  binary watcher databases so stale references disappear.
- Dynamic-LBD restart scheduling, tiered LBD retention and LBD improvement on
  clause reuse are optional policies; geometric restarts and ordinary LBD
  deletion remain the defaults pending broader paired evidence.
- Optional synthesis-role branching applies activity weights to gate
  operations, fanin selectors, truth variables, use variables and auxiliaries.
  Optional indexed forward subsumption skips an incoming clause when an
  existing clause is a subset. It does not vivify clauses or delete stronger
  clauses, and both features remain opt-in.
- Cross-budget CEGAR row reuse and a deterministic entropy-gain row policy are
  implemented in the synthesis frontend. Reused rows are exact target
  constraints; no learned clauses transfer between different budget formulas.
- Large at-most constraints fall back to a sequential threshold counter
  rather than silently being dropped by the old combinatorial clause limit.
- Reader cap definitions skip vacuous caps and use direct unit clauses or
  existing selectors where possible.

## Verification actually run

- Release CMake build, all four native targets, GCC/Linux: successful.
- Independent normalized signal enumeration: 128 three-input outputs; all
  32,768 normalized four-input outputs classified as exact 0..6 or >=7.
  Four-input normalized counts by minimum/lower category: 5, 24, 128, 470,
  1168, 3232, 5308, 22433.
- `tests/test_math_optimizations.py`: 1,199 CLI invocations passed, including
  all 256 complete three-input functions, 80 partial-care exact comparisons,
  120 generated upper-bound checks for four to six inputs, and 11 selected
  four-input comparisons. SAT witnesses independently re-simulated.
- Both bound modes were <= the recorded verified optimal size for all 153
  four-input targets with such a record in the earlier archive.
- The target range k=4..8 was excluded without SAT queries in both modes.
- A regression caught an initial zero-gate literal bound issue; it was fixed
  and the full above suite rerun successfully.

The compiler emitted an optimizer array-bounds warning in an inlined
std::vector copy from a unit-clause insertion; the build succeeded. No full
sanitizer run or independent DRUP check of the new constraints was performed.
Finite testing is not a general encoding proof. A separate attempt at a
fixed-budget original-versus-updated benchmark did not complete; no native
CDCL speedup is claimed. Percy was not rebuilt or rerun in this environment.
Historical measurements are not directly comparable with local wall time.

`--proof-prefix` retains the existing CNF/DRUP export for actual SAT queries.
Skipped budgets have no CNF or DRUP files; their exclusion follows from the
mathematical arguments and lookup data. An UNSAT proof of an augmented CNF
would still depend on the soundness of its mathematical pruning rules.

## Reproduce the lookup data

```
c++ -O3 -std=c++17 tools/enumerate_small.cpp -o enumerate_small
./enumerate_small > min3.csv
c++ -O3 -std=c++17 tools/enumerate_four.cpp -o enumerate_four
./enumerate_four > min4.csv
python tools/import_archived_bounds.py /path/to/SynSat-Research-20261128.zip archived_bounds.hpp
```

The generated CSV sequences are embedded in `complexity_bounds.cpp` and
`enumerated_bounds4.hpp`. The four-input generator used roughly 217 MB and
6 seconds locally. The opt-in cofactor residual-frontier bound and
NPN-canonical partial-residual cache are now implemented in the native
frontend. The frontier cap uses recursive lower bounds; it is not an exact
residual-complexity table. Remaining work includes a fully certified NPN4
exact-size database beyond six gates, alias-aware elimination, clause
vivification, binary-implication SCC simplification, general native
pseudo-Boolean propagation and exact local replacement libraries.

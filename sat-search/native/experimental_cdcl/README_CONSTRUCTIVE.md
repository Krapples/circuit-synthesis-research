# SynSat constructive synthesis and reusable witness library

This is a continuation of `SynSat-CPP-Mathematical-Optimization.zip`, not a
replacement for its soundness arguments. `README_IMPLEMENTATION.md` documents
the earlier mathematical constraints. All prior default search settings remain
unchanged; the new methods are selectable. C++17, no new runtime dependencies.

## Quick start (Windows PowerShell)

From `sat-search/native/experimental_cdcl`:

```powershell
cmake -S . -B build
cmake --build build --config Release
.\build\Release\synsat_synth_cli.exe --n 5 --tt 0xfffefef8 --start 4 --max 8 --constructive
```

The comparator should return `SAT`, `steps:8`, `method:cofactor-insertion`,
`conflicts:0`, and `mathematical_lower_bound:8`. The actual witness is printed
in the existing normalized AIG format. The first admissible budget is eight,
so a verified eight-gate witness completes the minimum proof using the existing
independent mathematical bound. No archived solver verdicts are needed.

Recommended experimental configuration:

```powershell
.\build\Release\synsat_synth_cli.exe `
 --n 5 --tt 0xfffefef8 --start 4 --max 8 `
 --constructive --constructive-attempts 50000 --constructive-extra-gates 2 `
 --witness-cache witnesses.txt --search-profile adaptive --light-conflicts 10000 `
 --cegar-order diverse --cegar-refine adaptive --initial-rows 4 `
 --truth-table-ops --prefix-colex --blocking-literals `
 --cofactor-reader-caps --reader-subsets 2 --recursive-gate-elimination `
 --single-reader-constraints --essential-input-coverage `
 --prune-output-canalization --full-noreapply
```

Use your usual `--max` and sound `--start` for other targets. No new external
solver is required. Linux: configure with `-DCMAKE_BUILD_TYPE=Release` and run
`./build/synsat_synth_cli` (adjust paths to your build). The original CLI and C
API still build. Windows validation was run on 2026-11-29; the exhaustive
witness-library test, solver suite, frontend suite and constructive suite are
summarized in `SYNSAT_ENGINE_UPDATE_20261129.md`.

## New implementation

- `constructive.cpp/.hpp`: library lookup, complemented-edge normalization,
  semantic deduplication of available signals, dead-gate removal, cofactor
  insertion, Shannon and positive/negative Davio composition with shared gates,
  one-gate pair functional
  decomposition, and bounded one-to-three-gate suffix extension. Every accepted
  candidate is simulated on all cared rows and again checked by the original
  synthesis interface before acceptance. No candidate failure proves UNSAT.
- `enumerated_witnesses.hpp`: generated independently by
  `tools/enumerate_witnesses.cpp`. One minimum witness per reachable normalized
  function with at most six gates. Signal-set enumeration retains one path per
  reachable set because every future gate depends only on the available signal
  functions, not how they were constructed. Covers all 128 normalized three-
  input functions and 10,335 normalized four-input functions, including constants
  and literals, whose witnesses are handled by the zero-gate path. Every witness
  was checked with an independent scalar simulator.
- `supplemental_witnesses.hpp`: 147 additional four-input NPN class witnesses,
  each independently simulated. 86 were found by a capped offline SAT search;
  61 were constructed by the new cofactor methods. Neither source implies a
  lower bound merely because it produced a witness. Signed input permutations
  and output phase transform these representatives to all members of the class.
  The combined library covers all 222 NPN4 classes and all 65,536 complete
  four-input truth tables. 138 of 222 classes (including trivial classes) have
  matching independent mathematical lower and witness upper bounds. The other
  84 remain open; their stored circuits are upper bounds only.
- `synthesis.cpp/.hpp`: minimum-search integration, deterministic diverse and
  entropy-gain CEGAR row selection, optional validated-row transfer across
  budgets, lightweight and adaptive search profiles, and opt-in synthesis-role
  branching / clause subsumption. A constructive upper
  bound caps the search, but no budget below it is skipped unless excluded by
  the existing lower bound or a definitive solver verdict. A verified witness
  contradicting the supplied lower bound raises an error. The caller must still
  supply a sound `--start`, as before.
- `complexity_bounds.cpp/.hpp`, `proof_checked_bounds4.hpp`: optional integration
  point for independently checked additional NPN4 exclusions. Disabled by
  default; generated header is empty in this delivery.

## Flags and semantics

| Flag | Effect |
|---|---|
| `--constructive` | Enable construction before monolithic SAT search; implies `--complexity-bounds`. |
| `--construct-only` | Return a checked `WITNESS` (upper bound) or `NO_WITNESS`; never claims a minimum or UNSAT. `--max` required, `--start` not required. |
| `--constructive-attempts N` | Candidate count cap (default 50,000). Does not count constant-time lookup initialization or guarantee a wall-time limit. |
| `--constructive-extra-gates 0..3` | Maximum suffix depth after a cofactor prefix (default 2). The one-gate insertion/decomposition stages are separate and still run if set to 0. |
| `--witness-cache PATH` | Read and append complete-function witnesses for up to six inputs; complemented targets share the same lookup. Implies complexity bounds. Can use a cached witness even without `--constructive`. |
| `--search-profile standard` | Preserve configured SAT formulation; default. |
| `--search-profile light` | Disable heavier reader, recursive elimination, single-reader, signed-path and full no-reapplication constraints during SAT. Keep sound cheap constraints. |
| `--search-profile adaptive` | Try the light formulation at each remaining budget, bounded across all incremental CEGAR solves; accept definitive results, or restart with the configured strong formulation on UNKNOWN. |
| `--light-conflicts N` | Cumulative light attempt limit per gate budget; default 10,000. Not a global time limit. |
| `--cegar-order diverse` | Deterministic farthest-first row selection with output-class balancing, using Hamming distance from already selected rows. |
| `--cegar-order information-gain` | Greedy deterministic entropy gain over target output, input bits, and cared local Boolean derivatives. This is a sampling heuristic, not an estimate of posterior probability over circuit models. |
| `--reuse-cegar-rows` | Seed larger gate budgets with cared rows used by earlier budgets. Rows are exact target constraints; learned clauses are not transferred. |
| `--synthesis-branching` | Apply role weights to operation, fanin, truth, use, and auxiliary variables. Experimental and off by default. |
| `--clause-subsumption` | Skip a new clause when the solver already has a subset clause. Experimental and off by default; it does not perform vivification or delete stronger clauses. |

Construction and profiles are currently monolithic-only; combining them with
`--fence-topology` is rejected rather than silently ignored. Existing fences
without these options continue to work. `--construct-only` deliberately cannot
produce UNSAT proofs. A lower budget excluded mathematically has no CNF or
DRUP proof artifact; the mathematical bound and its source provide its evidence.

Output includes `constructive_attempts`, `constructive_seconds`,
`constructive_upper_bound`, and `constructive_method`, in a separate JSONL
record. The per-budget `seconds` field measures the budget attempt, not the
preceding constructive search; use process wall time for end-to-end comparisons.
For an adaptive fallback, the budget stats include both attempts and the
variables/clauses/rows and any proof refer to the final attempt. The
`light_seconds`, `light_conflicts` and `light_fallback` fields expose the probe.

The row policy, row reuse, branching and subsumption switches remain opt-in
pending Percy comparisons on broader held-out targets. Row transfer is sound
because every transferred assignment was selected from the same `truth` and
`care` tables and is added as an ordinary exact row constraint in the later
budget's formula.

## Mathematical justification of construction

Let `g=f|x=a`. If a gate computes a signal `s` in a circuit for `g`, insert a
gate `h` that equals `s` whenever `x=a`, and equals a constant when `x=1-a`.
Replace any nonempty subset of uses of `s` with `h`, including the final output.
These two possibilities can be implemented by an AND/OR gate with the correct
free input phase. This preserves the selected cofactor. Full target simulation
is required for the other cofactor. The method is heuristic and does not assume
that all extensions are reachable from one stored cofactor realization.

Shannon composition builds `(not x AND f0) OR (x AND f1)` with sharing,
constant simplification, and free output phase. The result is an upper bound,
not the sum of the cofactor minima as a lower bound. Pair decomposition tests
whether grouping two variables through a single AND-type signal induces a
consistent residual partial function on the remaining inputs. If two cared
assignments give the same residual row but require different outputs, reject
that grouping. All successful decompositions are simulated end to end.

The library and cache only supply witnesses. Any exact result requires the
independent mathematical bound to match a checked witness or all remaining
smaller budgets to have been soundly excluded. Supplemental and cached
witnesses never strengthen the lower bound on their own. The witness cache
is a versioned text file (`SW1 n truth_hex k output inversion [op a b]...`).
Malformed or incorrect circuits are rejected; partial specifications are not
persisted as complete functions. Use separate cache files for parallel
processes (there is no inter-process file locking). Lower bounds for five-
input functions are recomputed from the mathematical machinery; the cache does
not yet store or import persistent UNSAT certificates or arbitrary lower claims.

## Complete the proof-backed NPN4 lower-bound database

The shipped library provides upper witnesses for all 222 classes, but only 138
are exact under the independent enumeration/restriction bounds. To work on the
remaining classes with an independent checker such as the project's pinned
`drat-trim`, first build with the checked extension **OFF**, then run:

```powershell
python tools/certify_npn4.py .\build\Release\synsat_synth_cli.exe `
  PATH\TO\drat-trim.exe --outdir npn4-proof-run --seconds 120 --check-seconds 180
```

The script retains solver/checker hashes, source hashes, exact CNFs, DRUP
proofs, checker logs and file hashes. It only advances a bound through a
consecutive sequence of `s VERIFIED` checks from the independent starting
bound. Timeouts and incomplete proofs do not advance a bound. A checked CNF
proof still assumes correctness/completeness of the minimum-search encoding
and the already established mathematical lower bound. The generated header is
an explicit, local trust decision; inspect the retained proof directory before
building with `-DSYNSAT_ENABLE_CHECKED_NPN4_BOUNDS=ON`. The script rewrites the
header for each run rather than merging unrelated evidence; retain previous
runs and review any desired merge. No additional DRAT certificates were checked
in this delivery (the independent checker was unavailable here). The script was
syntax checked, not exercised end to end with DRAT-trim. Do not claim a fully
certified NPN4 table until all open gaps are resolved.

## Reproduce the libraries

```sh
c++ -O3 -std=c++17 tools/enumerate_witnesses.cpp -o enumerate_witnesses
./enumerate_witnesses > enumerated_witnesses.hpp
python tools/build_npn4_library.py ./build/synsat_synth_cli --seconds 5 --workers 4
# Rebuild using the newly generated supplemental header before completing it:
cmake --build build --config Release
python tools/complete_npn4_library.py ./build/synsat_synth_cli
cmake --build build --config Release
```

The SAT witness stage uses only the old baseline search (no constructive flag).
Its exact coverage depends on the machine and per-class cap; do not interpret
repeated timeouts as lower bounds. The checked-in manifests retain the actual
results from this build. Offline generation costs must be accounted for or
reported separately when comparing reusable-database methods with Percy.

## Validation and measured result

Linux Release build succeeded. `ctest` checks every complete truth table from
zero through four inputs (65,814 tables total) with a separate scalar simulator;
40,252 of those individual tables meet the independent mathematical lower bound.
It also checks that all <=6-gate enumerated minima match witness size. The
previous 1,199-invocation test suite passes unchanged, and the new 241-invocation
suite passes, covering partial functions, generated larger circuits,
constructive minimum closure, deterministic CEGAR, adaptive fallback, the cache
and invalid-cache rejection.

Re-run:

```sh
ctest --test-dir build --output-on-failure
python tests/test_constructive.py ./build/synsat_synth_cli
python tests/test_math_optimizations.py ./build/synsat_synth_cli
```

Local serial comparison on comparator-07 (0xfffefef8), same prior math flags,
with only `--constructive` added to the new build:

| Seed | Prior package wall time | New package wall time | Prior conflicts | New conflicts |
|---:|---:|---:|---:|---:|
| 11 | 0.103680 s | 0.005240 s | 2,637 | 0 |
| 23 | 1.320861 s | 0.005153 s | 31,925 | 0 |
| 37 | 0.121794 s | 0.005415 s | 4,425 | 0 |
| Median | 0.121794 s | 0.005240 s | | |

All three new runs independently verify an eight-gate circuit. The median
speedup is approximately 23.2x over the prior SynSat build on this one target,
not over Percy. The offline library build cost is excluded. These are one run
per seed on the local Linux host, not a representative performance study.
See `tests/constructive_benchmark.json` for the actual JSONL records and timing.
The user's Windows Percy runs are from a different environment; no matched
Percy binary was available here. The adaptive profile and diverse CEGAR are
implemented and regression tested, not demonstrated to improve broad runtime.

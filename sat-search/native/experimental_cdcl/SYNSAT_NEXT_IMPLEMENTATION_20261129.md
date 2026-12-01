# SynSat core follow-up — 2026-11-29

## Scope and outcome

This implementation pass addresses the next low-level solver and CEGAR items that could be
implemented and checked without changing the target function or AIG gate cost. It adds saved
long-clause scan cursors, ratio-triggered clause-arena collection, order-preserving watcher
relocation, separate optional structural clause metadata, recent-activity retention signals,
binary implication redundancy elimination, seeded tie-breaking for information-gain CEGAR, and
selective cross-budget row reuse. New propagation and relocation counters are exposed through the
C API and both CLIs.

The changes do **not** establish that SynSat is faster than Percy overall. The comparison below
still shows a large lower-budget UNSAT gap on the selected five-input query.

## Restriction audit

| Item | Classification | Decision |
|---|---|---|
| Preserve the free-NOT, two-input AND/OR AIG function and gate-count semantics in comparable runs | Mathematical requirement | Retained. Every benchmark uses the existing AIG model and every SAT witness is independently simulated. |
| Treat timeout or interruption as UNSAT | Correctness requirement | Rejected. Stopped runs remain `UNKNOWN`. |
| Keep new unproven pruning opt-in and retain prior implementations as references | Repository research rule | Retained. Binary implication simplification and cross-budget CEGAR reuse remain explicit options. |
| Keep the previous 165-target clean screen, four-input targets, 10-second limits, and worker counts as universal research limits | Historical experiment settings | Removed as general limits. This pass used fixed-budget and end-to-end cases with Percy; the chosen two-target screen is still preliminary, not a held-out evaluation. |
| Optimize only one component at a time | Experimental convenience | Not imposed. The core changes were combined for integration tests; binary simplification was separately ablated in the Percy screen. |
| Treat the current CDCL and SSV architecture as fixed | Historical design choice | Not treated as a boundary. Larger solver and encoding redesigns remain open. |
| Use Percy as the external baseline | Explicit user instruction | Retained. Percy + Satoko was run on every group in the reported comparison. |

The Percy screen used 12 concurrent single-threaded solver processes (four task groups, three arms
per group) on a 12-core host. This is a resource choice for the run, not a permanent cap on future
research or worker count.

## Implementation

### Clause storage, propagation, and garbage collection

- `Clause` now carries a saved position within its non-watched literal tail. Propagation scans the
  tail circularly from that point and updates the cursor after a watch move or a complete scan.
  `long_clause_literal_scans` records the work.
- Scope, row, and variable-role histograms moved to a separate metadata vector. It is allocated
  only for scope-based reduction, so ordinary LBD/size policies do not pay for those annotations
  in each hot clause descriptor.
- Database reduction invokes collection only after estimated dead descriptor/arena payload
  reaches 25% of the current payload. Binary implication simplification still collects
  immediately because binary propagation directly references its clause IDs.
- Collection compacts existing watch lists in place, preserving the relative order of surviving
  entries and their vector capacity. It updates descriptor IDs and blockers, drops stale entries,
  and preserves the separate binary implication-list order. Live reason IDs are relocated too.
- Learned clauses keep lifetime `reason_uses` for diagnostics and maintain a decaying
  `recent_activity` score for retention. That score is halved at each reduction pass, used directly
  by scope utility, and breaks ties for the other deletion rankings.

### Binary implication simplification

For each binary clause `(a ∨ b)`, the solver searches the implication graph for a path
`¬a → b` or `¬b → a` that excludes the candidate clause itself. Such a path through other live
binary clauses entails the candidate. The solver skips clauses currently used as reasons, marks
proved-redundant clauses deleted, then performs an immediate collection. The option is disabled by
default.

The checked test CNF has 3 variables and 11 clauses. With the option enabled SynSat removed one
redundant binary clause, returned UNSAT, and exported a DRUP proof. DRAT-trim verified that proof
against the original, unmodified CNF. This checks the solver verdict for that CNF; it does not
prove that every implementation path is correct.

### CEGAR row selection and reuse

- Information-gain selection still maximizes the same entropy objective over output, input-bit,
  and local Boolean-derivative features. Equal-gain choices now use the configured RNG as reservoir
  tie-breaking, so runs are repeatable for a fixed seed but different seeds can explore different
  equally-scored rows.
- Cross-budget reuse now transfers only rows that were independently observed to mismatch a
  decoded candidate circuit and therefore added as exact target constraints. It no longer carries
  every row from an earlier budget's initial abstraction.
- This only changes the initial order/strength of the abstraction. Every final candidate is still
  checked against all cared truth-table rows.

### Profiling counters

The C API, Python adapter, synthesis aggregation, and CLI expose `watcher_clause_remaps`,
`binary_clause_remaps`, and `long_clause_literal_scans`; existing counters expose binary clauses
removed, watch movement, stale entries, database collections, and clause relocation. Full phase
timers, allocator/capacity telemetry, and memory-bandwidth profiling remain unimplemented.

## Comparison with Percy + Satoko

The benchmark scripts and JSON records are under
[`sat-search/results/synsat_core_followup_20261129`](../../results/synsat_core_followup_20261129).
They pin Percy revision `3931696479a01d0065c84b3089b4fce52b7731fc`, run three seeds per target,
use a 30-second per-arm ceiling, and stop unfinished peers ten seconds after the first arm exits.
All arms are single-threaded. The fixed-budget test compares the current SynSat configuration with
binary simplification off/on and Percy. The end-to-end test searches k=4..8.

### Fixed-budget results

| Query | SynSat core | SynSat + binary simplification | Percy + Satoko |
|---|---:|---:|---:|
| parity3, k=5 (UNSAT), completion | 3/3 | 3/3 | 3/3 |
| parity3, k=5, median solver time | 0.0200 s | 0.0196 s | 0.0040 s |
| comparator-07, k=7 (UNSAT), completion | 0/3 | 1/3 | 3/3 |
| comparator-07, k=7, completed solver time | — | 8.985 s (one run) | 0.581 s median |

On parity3, the binary simplifier's median change is small and seed variation is comparable. On the
five-input k=7 exclusion, it completed one of three trials just inside the peer grace; the two
unfinished trials stayed `UNKNOWN`. Core-only SynSat completed none of three within the grace.
This is an encouraging but weak signal for the binary-graph option, not enough evidence to promote
it or claim a general speedup. The single completed SynSat run is about 15.4× Percy’s median solver
time.

### End-to-end results

- `parity3`, minimum k=6: all three SynSat core and binary runs and all three Percy runs found
  independently validated witnesses. Median process wall times were 0.129 s, 0.128 s, and 0.040 s
  respectively. Percy was about 3.2× faster end to end on this small case.
- `comparator-07`, k=4..8: Percy completed all three searches, proving k=7 UNSAT and finding a
  valid k=8 witness in each. Both SynSat configurations proved k=4, k=5, and k=6 UNSAT, then were
  stopped during k=7 after the 10-second peer grace; their overall results are `UNKNOWN`. Percy’s
  median end-to-end process time was 1.149 s. No SynSat minimum claim is made for this run.

These are different synthesis encodings and solver histories, so the comparison is end-to-end;
it is not an identical-CNF backend attribution. The measured gap confirms that below-minimum UNSAT
search remains the main bottleneck on this target. The fact that binary simplification sometimes
finishes and sometimes does not within the grace window suggests more instrumentation and controlled
repeats are needed before changing defaults.

### Identical-CNF replay across SynSat, CaDiCaL, and plain Satoko

To separate backend behavior from encoding behavior, the final k=7 CEGAR instance exported by
SynSat was replayed unchanged by three solvers. It contains 532 variables and 12,288 clauses; its
SHA-256 is `c1b0c1462730ee44cce0f1ae3378d5070afc96ae9a06ab5b7d9c7988caf5a353`. The SynSat DRUP
proof for this exact CNF was accepted by DRAT-trim (`s VERIFIED`). The CNF was solved concurrently
with a 30-second ceiling and 10-second peer grace; all three arms completed.

| Backend | Configuration | Process wall | Solver work |
|---|---|---:|---|
| SynSat | binary simplification, blocking literals, forward subsumption | 8.598 s | 205,735 conflicts; 266,228 decisions; 11.84 M propagations |
| CaDiCaL 3.1.0 | `--unsat` | 8.679 s | 8.41 s process time; peak RSS 13.95 MB |
| Satoko | plain DIMACS reader and `satoko_create` defaults, no Percy synthesis frontend | 11.008 s | 10.962 s solver time; 349,736 conflicts; 437,408 decisions; 15.05 M propagations |

SynSat and CaDiCaL were essentially tied on this one CNF; plain Satoko took about 1.28 times as
long. The run is a single concurrent trial, so these small differences should not be generalized.
The command and logs are in [`identical_cnf_tuned_satoko_backend.json`](../../results/synsat_core_followup_20261129/identical_cnf_tuned_satoko_backend.json)
and the `satoko_cnf_*` files. The verified CNF, proof, and hashes are recorded in the
[k=7 proof manifest](../../results/synsat_core_followup_20261129/comparator07-k7-proof-manifest.json).
The standalone Satoko probe and CMake recipe are [`satoko_cnf_cli.cpp`](../../results/synsat_core_followup_20261129/satoko_cnf_cli.cpp)
and [`CMakeLists.txt`](../../results/synsat_core_followup_20261129/CMakeLists.txt) in that result directory.
The probe links Percy/Satoko source revision `3931696479a01d0065c84b3089b4fce52b7731fc` directly,
calls `satoko_parse_dimacs` and `satoko_solve`, and uses `satoko_create`'s default options without
calling the Percy synthesis frontend.

This result first showed that the native CDCL backend is not materially behind CaDiCaL on SynSat's
own k=7 formula when blocker and simplification options are enabled. Plain Satoko is slower there.
The next replay compares all three on Percy's own final formula to separate formula difficulty from
backend behavior more directly.

### Percy final-CNF replay and plain Satoko comparison

The pinned Percy driver now has an opt-in `--dump-final-cnf` mode that records clauses at the SAT
wrapper boundary. This preserves the complete permanent clause stream emitted by the encoder and
incremental CEGAR rows, without Satoko's learned clauses or post-solve trail assignments. On
comparator-07 at exactly k=7, Percy produced 11 counterexample rows and a 467-variable, 16,020-clause
CNF. The exported formula's SHA-256 is
`bd72680b761a8c3842614884a4ef081d61d950b7153a038a8136a44d8348fe33`. The driver separately
reported 9,117 active original clauses after Satoko's internal simplification; that is a different
count from the full 16,020-clause stream exported for cross-solver replay.

Percy's formula and SynSat's formula were each solved by three backends in three concurrent rounds
(six single-threaded processes per round), with a 30-second cap and 10-second peer grace per
formula. The table gives median process wall time, including DIMACS parsing and process startup.
Every arm returned UNSAT in all three rounds.

| Final k=7 CNF | Variables | Clauses | SynSat median | CaDiCaL 3.1.0 median | Plain Satoko median |
|---|---:|---:|---:|---:|---:|
| Percy CEGAR | 467 | 16,020 | 0.879 s | 0.838 s | 0.679 s |
| SynSat CEGAR | 532 | 12,288 | 8.757 s | 8.878 s | 11.128 s |

For each backend, Percy's formula is much easier to refute in this matched replay: about 10.0× for
SynSat, 10.6× for CaDiCaL, and 16.4× for plain Satoko. Both formulas encode the same target and
seven-gate AIG budget, but they differ in variable layout, symmetry clauses, and CEGAR row sequence.
Clause count alone does not explain the result: Percy emits more clauses but fewer variables. The
replay supports the diagnosis that formula structure and CEGAR/frontend choices account for most of
the observed gap on this instance. It does not prove which individual frontend choice is responsible.

Internal work counters support the timing result. On Percy's formula, SynSat used 36,642 conflicts,
51,942 decisions, and 1.535 million propagations; on SynSat's own formula, it used 205,735
conflicts, 266,228 decisions, and 11.84 million propagations. CaDiCaL's conflict counts were
53,876 and 383,354 respectively. Plain Satoko used 42,206 conflicts and 1.364 million
propagations on Percy's formula, versus 349,736 conflicts and 15.05 million propagations on
SynSat's. These are solver-specific work counts and should not be compared numerically across
solver families.

For plain Satoko, the formula change also reduced its reported clause inspections from 1.399 billion
to 62.76 million (22.3×), and propagations by about 11×. This points to less propagation scanning
on Percy's formula for Satoko; it still does not identify which frontend choice causes the change.

The Percy formula was independently checked: SynSat produced a DRUP proof for the exported CNF,
and DRAT-trim printed `s VERIFIED`. This certifies the CNF's UNSAT result; it does not by itself
prove that either synthesis encoding is complete for every legal circuit. Artifacts include the
[export log](../../results/synsat_core_followup_20261129/percy_exact_cnf_export.stdout.jsonl),
[proof manifest](../../results/synsat_core_followup_20261129/percy-comparator07-exact-k7-proof-manifest.json),
[three-round backend results](../../results/synsat_core_followup_20261129/cross_frontend_backend_repeats.json),
the [CNF export notes](../../results/synsat_core_followup_20261129/README_CNF_REPLAY.md),
and the exact [CNF](../../results/synsat_core_followup_20261129/percy-comparator07-exact.k7.cnf),
[DRUP proof](../../results/synsat_core_followup_20261129/percy-comparator07-exact.k7.drup), and
[DRAT-trim log](../../results/synsat_core_followup_20261129/percy-comparator07-exact-k7-drat-trim.log).
The standalone [replay driver](../../results/synsat_core_followup_20261129/cross_frontend_backend_repeats.py)
records raw per-run logs and applies the 10-second peer grace. The opt-in export is implemented in
[`percy_run.cpp`](../../baselines/percy_driver/percy_run.cpp); its local build recipe is
[`percy_cnf_dump_CMakeLists.txt`](../../results/synsat_core_followup_20261129/percy_cnf_dump_CMakeLists.txt).

This matches the end-to-end finding: Percy's own run proves k=7 UNSAT in about 0.55–0.59 seconds,
while SynSat's proof-producing run takes about 8.8–9.0 seconds. Plain Satoko is fastest on Percy's
formula, but it is slowest of the three backends on SynSat's formula; SynSat and CaDiCaL remain
close there. We should prioritize frontend/CEGAR diagnostics now: why does the current SynSat run need
14 rows and produce a much harder formula than Percy's 11-row run? Test row order, first-row choice,
and symmetry/variable encoding with matched proofs before attempting to retune the CDCL core or
promote new defaults. This is one target and three timing rounds, so it is a strong diagnosis for
this case, not evidence of general superiority.

## Proof checker

I built the MIT-licensed DRAT-trim checker from its upstream repository at commit
`2e3b2dc0ecf938addbd779d42877b6ed69d9a985` in the local `.scratch/drat-trim-20261129` directory,
using a small Windows timing/stdio compatibility header. It independently printed `s VERIFIED` for
the new binary-redundancy proof and the existing XOR k=1 and k=2 proofs. The checker source and
license are retained with that scratch installation; the binary is not part of SynSat's build or
the repository source. DRAT-trim's upstream documentation describes its DRAT certificate checking
role and MIT license: <https://github.com/marijnheule/drat-trim>.

## Verification

The Release C++ targets rebuilt successfully with MSBuild `/m:12`. After the final source change:

- `test_synsat.py`: 15 tests passed, including small-CNF exhaustive differential tests, assumption
  recovery, interruption replay, proof checks, binary simplification, and repeated database GC.
- `tests/test_constructive.py`: 242 independent CLI invocations passed, including selective row
  reuse, fixed-seed information-gain reproducibility, and witness simulation.
- `test_synthesis_frontend.py`: PASS, including exhaustive two-input minima, partial-care cases,
  prefix/colex, truth-table operators, and proof generation.
- `tests/test_math_optimizations.py`: 1,199 CLI invocations passed.
- CTest: 1/1 passed, including exhaustive scalar witness validation across 65,814 truth tables.
- DRAT-trim printed `s VERIFIED` for the binary-redundancy UNSAT proof and both exact k=7 CEGAR
  formulas (the SynSat-exported and Percy-exported CNFs).

These checks establish tested behavior on the listed finite cases. The structural graph argument
for binary redundancy is mathematical, but the full synthesis encoding and all symmetry reductions
are not formally verified by these tests. The original end-to-end benchmark logs remain solver
verdicts; only the exact fixed-k formulas named above have independent DRAT-trim-checked UNSAT
proofs. Stopped SynSat jobs remain unknown.

## Remaining audit items and next work

| Proposed item | Current state |
|---|---|
| Saved scan positions, dead-memory-triggered GC, order-preserving watcher relocation, recent-activity retention | Implemented in this pass; covered by solver regressions and profiling counters. |
| Binary implication graph simplification | Implemented opt-in; one direct DRAT-trim checked UNSAT regression. Wider proof-backed and runtime evaluation is open. |
| Fine-grained profiling | Counters added; phase timing, allocator high-water marks, and propagation microbenchmarks remain open. |
| Adaptive structural/VSIDS switching | Static role-weighted branching already exists; automatic switching has not been implemented or tested. |
| Clause vivification | Not implemented. A sound implementation needs a separate root-level RUP/inprocessing path and proof regression. |
| Native cardinality/PB propagation | Native at-most-one propagation and frontend exactly-one selection are implemented for proof-free runs; proof and trace modes expand to explicit CNF. General native PB propagation remains open. |
| Shared-node skeleton | Already represented by the SSV selector DAG: each gate may select earlier signals, so downstream gates and the output can share internal nodes. |
| Residual frontier | An opt-in cofactor reader-frontier bound uses recursive restricted-function lower bounds. It is a lower-bound rule with small exhaustive coverage, not an exact residual-complexity table or a formal proof. Functional cut-capacity and multi-output regional bounds remain open. |
| Variable identification, local optimality certificates, target automorphisms | Not added in this pass; each needs a pinned theorem/encoding and differential soundness checks before use for pruning. |
| Recursive alias elimination, semantic redundancy, lazy mathematical conflicts | Existing constant/restriction bounds and several structural reductions cover only subsets. Alias identity and a general lazy conflict generator remain open. |
| Multiple optimal witnesses, meet-in-the-middle, multi-gate replacement, witness-guided SAT branching | The existing constructive path includes cached witnesses, semantic signal deduplication, cofactor/reader constructions, and Davio candidates. General regional replacement, MITM, and witness-guided branching remain open. |
| Complete proof-checked NPN4 lower-bound database | `proof_checked_bounds4.hpp` remains empty of additional certified bounds; the archived/enumerated witness data does not fill that proof gap. |

Next, run a row-order and encoding ablation on this target and at least one held-out five-input
target, measuring both generated-CNF backend difficulty and full synthesis runtime. Use identical
initial rows and compare Percy order, SynSat information-gain order, full-table encoding, and
adaptive CEGAR batches. Keep correctness claims tied to independently checked proofs and avoid
promoting a default from this one target. Then reclassify the bottleneck using the new backend work
counters. In parallel, prove and test a target-automorphism quotient or small exact residual-frontier
bound on exhaustive low-input instances. A native-cardinality prototype should follow only after its
reason clauses can be emitted and independently checked.

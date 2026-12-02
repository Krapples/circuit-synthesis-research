# SynSat Native C++ Changes: Results and Detailed Timings

**Date:** 2026-11-29  
**Baseline:** Percy CEGAR + Satoko (`3931696479a01d0065c84b3089b4fce52b7731fc`)  
**Target:** 5-input truth table `0x887939a6`, free-NOT two-input AND/OR AIG cost model  
**Machine/run policy:** Percy and SynSat ran concurrently; each had a 60-second cap and the peer received a 10-second grace period after the first exit. Timing therefore includes contention. These are saved development runs, not a controlled multi-seed benchmark.

## Changes covered

The C++ implementation includes CDCL binary implication lists, interruption-safe propagation replay, recursive learned-clause minimization and binary self-subsumption, indexed VSIDS heap, solver counters, packed truth-table simulation, output-phase normalization, configurable exactly-one encodings and CEGAR refinement, plus opt-in mathematical pruning: output-canalization selector removal, cofactor reader caps for arbitrary selected subset sizes, essential-input coverage, and signed positive/negative path constraints.

The optimization and pruning flags remain opt in where documented. The timings below do not measure signed-path constraints or every new configuration. Do not infer an improvement for an unmeasured feature.

## Percy comparison: single budget k=7

Each row is an independent concurrent run for the same target and budget. Percy is repeated in each pair; the same pinned executable and settings were used. `Elapsed` is process wall time from the comparison harness. `Solver time` is the solver-reported budget time. SynSat/Percy may encode different CEGAR row sequences and CNFs.

| Configuration | Solver | Status | Elapsed wall (s) | Solver time (s) | Rows | Vars | Clauses | Conflicts | Decisions | Propagations |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Reference: indexed heap, no new pruning | Percy + Satoko | UNSAT | 2.172 | 2.123 | 12 | 467 | 7,543 | 96,658 | 121,813 | 3,965,196 |
| Reference: indexed heap, no new pruning | SynSat | UNSAT | 4.484 | 4.430 | 13 | 525 | 11,692 | 103,939 | 133,820 | 6,835,711 |
| Cofactor reader caps, subsets ≤2 | Percy + Satoko | UNSAT | 2.171 | 2.159 | 12 | 467 | 7,543 | 96,658 | 121,813 | 3,965,196 |
| Cofactor reader caps, subsets ≤2 | SynSat | UNSAT | 3.223 | 3.189 | 13 | 630 | 13,085 | 75,185 | 99,546 | 6,171,451 |
| Output canalization selector pruning | Percy + Satoko | UNSAT | 2.121 | 2.090 | 12 | 467 | 7,543 | 96,658 | 121,813 | 3,965,196 |
| Output canalization selector pruning | SynSat | UNSAT | 7.405 | 7.370 | 14 | 452 | 10,550 | 157,520 | 205,246 | 9,699,541 |
| Reader caps + output canalization | Percy + Satoko | UNSAT | 2.119 | 2.102 | 12 | 467 | 7,543 | 96,658 | 121,813 | 3,965,196 |
| Reader caps + output canalization | SynSat | UNSAT | 6.547 | 6.529 | 14 | 557 | 11,745 | 135,742 | 181,516 | 10,811,829 |

In this sample, the reader-cap run was faster than the prior SynSat reference (3.189 vs 4.430 seconds solver time), while output canalization and the combination were slower (7.370 and 6.529 seconds). Percy finished each matched run in about 2.1 seconds, so it remained faster in every pair. Since these were separate runs with differing CEGAR histories and concurrent resource contention, these deltas are suggestive only.

## Minimum-search range k=4 through k=8

A separate concurrent run measured each budget sequentially within the range. Percy completed the range in 48.094 seconds. SynSat completed k=4 through k=7 and was stopped by the 10-second peer-grace rule before finishing k=8; its final status is correctly `UNKNOWN`, not UNSAT.

| k | Percy status | Percy solver time (s) | Percy conflicts | SynSat status | SynSat solver time (s) | SynSat conflicts | SynSat rows |
|---:|---|---:|---:|---|---:|---:|---:|
| 4 | UNSAT | 0.003249 | 480 | UNSAT | 0.007986 | 688 | 8 |
| 5 | UNSAT | 0.014098 | 1,989 | UNSAT | 0.065893 | 4,118 | 9 |
| 6 | UNSAT | 0.140383 | 11,823 | UNSAT | 0.628897 | 21,098 | 11 |
| 7 | UNSAT | 2.802953 | 89,473 | UNSAT | 7.282448 | 125,647 | 14 |
| 8 | UNSAT | 45.080287 | 862,533 | UNKNOWN at grace stop | — | — | — |

For the k=7 SynSat run, minimization removed 2,516,066 literals from 4,648,648 pre-minimization learned-clause literals. This did not close the runtime gap. The run used different encodings and row sequences; it does not isolate the CDCL backend.

## Independent proof-check timing

For the reader-cap k=7 result, the generated CNF had 630 variables and 13,085 clauses. DRAT-trim checked the accompanying DRUP proof and returned `s VERIFIED` in **4.507 seconds**. This checks UNSAT of that exact augmented CNF. Its relationship to the original synthesis problem remains conditional on the reader-cap reduction being sound; proof checking does not prove the reduction itself.

## Verification status

- The C++ frontend regression passed exhaustive minimum checks for all 16 two-input functions, including signed paths, and partial-care comparisons with independently evaluated witnesses.
- The subset-reader-cap test now exercises subset size 3.
- The CDCL regression suite passed 11 tests before the final reader-subset range extension; that last extension changed subset enumeration only. The frontend suite was rebuilt and passed after it.
- `git diff --check` passed.
- Finite tests do not establish general encoding correctness. No broad held-out Percy study has been run, and no speedup is claimed for signed paths.

## Interpretation and next measurements

The k=7 lower-budget UNSAT query remains the useful diagnostic. Cofactor reader caps reduced conflicts in one sample but added variables and clauses; output selector pruning removed variables yet increased conflicts and time. The next timing study should repeat on a held-out target set, capture per-instance variation, and compare identical exported CNFs across backends separately from end-to-end CEGAR runs. Signed-path constraints need their own ablation before any performance conclusion.

## New mathematical implementation: Windows validation and timing

The later implementation adds enumerated lower-bound tables, recursive cofactor bounds, single-reader constraints, and symbolic gate elimination. It was built with MSVC Release in this workspace. Its dependency-free integration test completed **1,199 CLI invocations**, covering all 256 complete three-input functions, 80 partial-care comparisons, 120 generated four-to-six-input upper-bound checks, 11 selected four-input comparisons, and the five-input target bound. The existing native suite also passed: 11 CDCL regression tests and the synthesis frontend suite.

For `0x887939a6`, safe enumeration and cofactor reasoning returned a **nine-gate lower bound**. Seven `--bound-only` process runs took 0.010858, 0.009784, 0.008621, 0.009870, 0.049258, 0.010837, and 0.009445 seconds; median **0.009870 s**. The measured process outlier is retained. A separate `--start 4 --max 8 --complexity-bounds` invocation reported `first_budget: 9`, returned `UNSAT_WITHIN_RANGE`, and took **0.009221 s** without SAT calls. These are local process-launch timings, not solver throughput or a Percy comparison.

An optional historical table raises this target's bound to ten, with `archived_bounds_enabled: true`. That result depends on unverified historical Percy UNSAT verdicts and is conditional; it must not be presented as a certified lower bound. The safe nine-gate bound also does **not** establish a nine-gate witness or an exact minimum. The attached implementation's own README reports Linux medians (1.83 ms safe, 4.37 ms conditional); they are kept separate from these Windows measurements and are not directly comparable.

### Direct concurrent Percy comparison

Percy CEGAR + Satoko and the safe SynSat complexity-bound mode were launched together on the same target and budget range, with a 60-second arm cap and a 10-second peer grace. On k=4..7 both completed: Percy returned UNSAT for each budget in 2.137485 s total (36 incremental SAT calls); SynSat excluded the range in 0.057010 s with zero SAT calls. The ratio is about 37.5x in this single run, but the methods differ and both share machine contention. Treat this as an end-to-end comparison of two ways to establish the range result, not a CDCL backend speed comparison.

On k=4..8, SynSat excluded the range in 0.056902 s. Percy completed k=4..7, then was stopped during k=8 after the 10-second peer grace, so its correct overall result is UNKNOWN. A previous Percy-only-complete run finished k=4..8 in 48.093769 s; that historical result is contextual evidence, not the paired timing. The full per-budget records were recorded under `sat-search/results/synsat_math_percy_20261129/`, which is absent from this checkout; the reported values cannot be replayed from raw records here.

For the exact k=9 query, the recommended SynSat mathematical configuration returned UNSAT in 0.158839 s process wall time and 0.100452 s solver time, with 3,263 conflicts, 7,655 decisions, 620,639 propagations, 1,518 variables, and 24,245 clauses. Percy was stopped at 10.186 s after the peer grace and is UNKNOWN at k=9; it produced no final record. A separate SynSat proof-export run generated a DRUP proof for the 1,518-variable, 24,245-clause CNF. DRAT-trim returned `s VERIFIED` in 0.117 s. This validates the augmented CNF's UNSAT verdict, conditional on the mathematical restrictions and encoding being sound. It does not establish a 10-gate witness or the exact minimum. The run record and proof files were recorded under `sat-search/results/synsat_math_percy_20261129/k9/`; that directory is absent from this checkout, so the reported proof check cannot be repeated from the retained files.

The next exact budget, k=10, was run alone with the same target, configuration, seed 37, and four initial CEGAR rows. A 30-second per-budget wall cap expired at **30.020566 s** before a budget record was emitted. The process was stopped and recorded **UNKNOWN**. Thus k=9 is the highest completed budget within 30 seconds in this run; k=10 remains unresolved. No higher budgets were launched. The progress record and logs were recorded under `sat-search/results/synsat_math_percy_20261129/k_scaling/`; that directory is absent from this checkout, so the raw timeout record cannot be replayed here.

For a more useful k=10 baseline, Percy CEGAR + Satoko was run alone with a 30-second cap on the same target and also returned UNKNOWN without a budget record. A 12-seed SynSat k=10 sweep produced no completed budget result: seed 0 reached its 30-second cap, then the remaining 11 single-thread workers ran for the 10-second peer grace and were stopped. The concurrent sweep contends for CPU, so these are only threshold/robustness observations, not per-seed performance estimates. Neither implementation emitted interim solver counters before completion; the reason for the k=10 stall remains unknown. The referenced `k_scaling/` and `k10_seed_sweep/` records were under `sat-search/results/synsat_math_percy_20261129/`, which is absent from this checkout. The reported timeouts remain historical report evidence and cannot be replayed here.

## Source records

The Percy comparison tables above were transcribed from records with these historical names; the raw files are absent from this checkout:

- `random-5101-0_percy_vs_synsat_k4_to_8.json`
- `random-5101-0-indexed-heap-k7_percy_vs_synsat_k7_to_7.json`
- `random-5101-0-reader-prune-k7_percy_vs_synsat_k7_to_7.json`
- `random-5101-0-output-filtered-k7_percy_vs_synsat_k7_to_7.json`
- `random-5101-0-combined-filtered-k7_percy_vs_synsat_k7_to_7.json`

The raw logs and machine-readable records were recorded under `sat-search/results/synsat_backend_diagnostic_20261128/`, and the proof pair under `sat-search/results/synsat_native_optimization_20261129/`. Neither directory is present in this checkout, so this report preserves the historical measurements and stated checker outcome without claiming that the raw records or proof can be replayed here.

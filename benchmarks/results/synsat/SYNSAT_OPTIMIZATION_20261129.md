# SynSat Optimization Milestone — 2026-11-29

## Implemented

This milestone targets the highest-value source changes from the supplied optimization plan while retaining the free-NOT, two-input AIG cost model and existing APIs as defaults.

- Binary clauses now use per-literal implication lists and bypass general watched-clause scans. Binary clauses remain protected from deletion, so every implication retains a valid reason.
- Interruption checks cover binary propagation. The propagation cursor stays on the current trail assignment until both its implications and long-clause watchers finish, allowing safe replay after interruption.
- First-UIP clauses are minimized using recursive implication-reason closure and self-subsuming resolution against retained binary clauses. The asserting literal is kept; backtrack level and LBD are recomputed afterward. A runtime/API switch and `--no-clause-minimization` support ablation.
- LBD uses a level timestamp array rather than `std::set`. Structural clause metadata is calculated only for scope reduction, and reduction computes the reason-lock bitmap once per pass.
- The VSIDS branching queue is now an indexed binary heap. Assignments remove a variable immediately, backtracking reinserts it, and activity bumps update its position without stale duplicate entries.
- Propagation and minimization counters are exposed by the C API and CLI.
- A cared all-zero row now fixes the free output phase, eliminating the output-inverter variable and its row clauses; that row is omitted from the initial abstraction. If row zero is a don't-care, the phase variable remains.
- Circuit simulation for up to six inputs now evaluates all rows in packed `uint64_t` words. A partial-care regression caught and corrected a minterm-bit swap before this feature was retained.
- Selectable `sequential`, `pairwise`, and `hybrid` exactly-one encodings are available; the default stays sequential. Prefix-colex retains the sequential prefix representation it depends on.
- An opt-in factored-mux encoding separates fanin selection from per-gate operator semantics. It passed the exhaustive two-input minimum and witness checks; no performance advantage is claimed yet.
- CEGAR supports single-row (default), bounded batch, all-failing-row, and adaptive batch refinement. Random row selection is seeded and batches contain distinct counterexamples.
- Full no-reapplication already existed in the repository and remains restricted to increasing minimum search, where its stated argument applies.

## Verification

Build command:

```powershell
$cmake = 'C:\Program Files\Microsoft Visual Studio\18\Community\Common7\IDE\CommonExtensions\Microsoft\CMake\CMake\bin\cmake.exe'
& $cmake --build synsat/build --config Release --target synsat synsat_cli synsat_synth_cli -- /m:12 /verbosity:minimal
```

Checks completed after the final native build:

- `python -B synsat/tests/test_synsat.py` — 11 tests passed, including incremental assumptions, interruption recovery, exhaustive small-CNF differential checks, and proof regressions.
- `python -B synsat/tests/test_synthesis_frontend.py` — passed exhaustive two-input minima with sequential, pairwise, and hybrid cardinality; CEGAR batch/all/adaptive XOR checks; partial-care checks; topology and prefix-colex checks; and existing witness/proof checks.
- Fresh two-input XOR k=1 and k=2 CNFs and DRUP proofs, generated after the indexed-heap change, were checked by the bundled Windows `drat-trim.exe`; both printed `s VERIFIED` in the historical run. The files were recorded at `sat-search/results/synsat_native_optimization_20261129/xor_indexed.k{1,2}.{cnf,drup}`, but that directory and the proof pairs are absent from this checkout, so the check cannot be repeated here.

These checks cover finite test instances. They do not prove the general soundness of the synthesis encoding or its reductions.

## Percy development comparison

The pinned Percy CEGAR + Satoko binary and current SynSat ran concurrently on `random-5101-0`, truth table `0x887939a6`, five inputs, budgets 4–8, 60-second per-arm cap, and the requested 10-second peer grace. The first arm to finish was Percy at 48.09 seconds; SynSat was stopped after the grace period and correctly recorded `UNKNOWN` overall.

| Budget | Percy + Satoko | SynSat after this milestone |
|---:|---:|---:|
| 4 | UNSAT, 0.003 s | UNSAT, 0.008 s |
| 5 | UNSAT, 0.014 s | UNSAT, 0.066 s |
| 6 | UNSAT, 0.140 s | UNSAT, 0.629 s |
| 7 | UNSAT, 2.803 s, 89,473 conflicts | UNSAT, 7.282 s, 125,647 conflicts |
| 8 | UNSAT, 45.080 s, 862,533 conflicts | UNKNOWN at peer-grace stop |

The run showed that minimization removed 2,516,066 literals from 4,648,648 pre-minimization learned-clause literals in the k=7 query. Despite this, SynSat remained about 2.6 times slower at k=7. The encodings, row sequences, and solver histories differ, and both processes contended for resources, so this result is a workload signal rather than a backend attribution. It does not show that SynSat beats Percy.

After adding the indexed heap, a separate k=7-only run on the same target returned Percy UNSAT in 2.123 seconds and SynSat UNSAT in 4.430 seconds (103,939 SynSat conflicts). This is a single concurrent run, and the SynSat row sequence differed from Percy. It indicates that the target still favors Percy; it cannot isolate the heap's effect from run-to-run and encoding differences.

The machine-readable records and raw logs were recorded under `sat-search/results/synsat_backend_diagnostic_20261128/`, including `random-5101-0_percy_vs_synsat_k4_to_8.json` and `random-5101-0-indexed-heap-k7_percy_vs_synsat_k7_to_7.json` with their stdout and stderr logs. That directory is absent from this checkout; the measurements remain historical report evidence and cannot be replayed from retained raw files here.

## Not implemented in this milestone

The plan's larger redesigns remain open: compact clause-arena storage and garbage collection; dynamic LBD restart control; tiered retention and LBD updates; root inprocessing; synthesis-role branching; transferring safe row sets between budgets; and a broad held-out Percy comparison matrix. The factored mux and alternative cardinality/CEGAR choices need broader performance ablations. No claim is made that every proposal item is complete or that the new techniques improve end-to-end performance yet.

## Next critical experiment

Use the saved identical CNFs and incremental CEGAR sequences to compare SynSat with its minimizer on/off and mature backends under matched resources. Then evaluate alternative cardinality and CEGAR settings against Percy on held-out targets. Profile conflict-analysis overhead before prioritizing the heap and clause-arena rewrites. Keep unresolved outcomes as `UNKNOWN`.

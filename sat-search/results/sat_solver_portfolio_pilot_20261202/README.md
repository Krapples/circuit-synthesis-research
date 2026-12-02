# Parallel SAT solver pilot

## Result

Both external solvers returned the expected verdict on all seven prepared synthesis CNFs. Every SAT assignment from both solvers passed an independent check against every clause of its exact SHA-256-pinned DIMACS input.

Painless's four-worker Kissat portfolio was faster than Mallob in this single run on all seven cases. The comparison is a small screening result, not a general solver ranking: it uses one run per formula, a single host, and only three 5-input function families plus one read-once control.

| Function / gate budget | Expected | SynSat reported seconds | Mallob wall seconds | Painless wall seconds | SAT model check |
|---|---:|---:|---:|---:|---|
| read-once-07, k=4 | SAT | 0.0043 | 0.479 | 0.105 | both passed |
| hypergraph-07, k=6 | UNSAT | 1.1439 | 2.473 | 0.941 | n/a |
| hypergraph-07, k=7 | SAT | 0.4575 | 1.689 | 0.252 | both passed |
| graph-01, k=7 | UNSAT | 11.8136 | 10.502 | 6.150 | n/a |
| graph-01, k=8 | SAT | 6.2811 | 1.436 | 0.511 | both passed |
| comparator-07, k=7 | UNSAT | 11.9218 | 9.974 | 5.090 | n/a |
| comparator-07, k=8 | SAT | 10.4695 | 1.255 | 0.605 | both passed |

External wall times include process startup. SynSat times are the CLI's reported seconds. The table therefore gives a useful screening signal, not a controlled speedup estimate. The project run also checked DRUP proofs for its three UNSAT results; this pilot did not obtain independently checked UNSAT proofs from Mallob or Painless. Treat their UNSAT outcomes as solver verdicts only.

## What was tested

The inputs are complete 5-input Boolean functions in the free-NOT, two-input AND AIG model. SynSat generated each final CNF with all truth-table rows present. Both external solvers received the same seven frozen files in `instances/`; SHA-256 values and DIMACS headers are in [SHA256SUMS.tsv](instances/SHA256SUMS.tsv).

- Mallob used the current upstream SAT-only build with its Kissat backend, one MPI process, four application threads, and a 60-second per-instance limit.
- Painless used the current upstream framework with four local workers, `-solver=k` (Kissat only), its default local HordeSat clause-sharing strategy, and a 60-second per-instance limit. The upstream README identifies its bundled Kissat as v4.0.2. This is the framework's embedded Kissat portfolio, not a reproduction of the distinct SAT Competition PL-Kissat v4.0.4 configuration.
- Both ran serially, one instance at a time, inside Ubuntu 24.04 under a Docker limit of four CPUs and 12 GB RAM.

Mallob source revision: `b60a24f28ac75d3276ee1c6e4b32c21e7a4539de`. Painless source revision: `31e6cf957cd2bb442b41f075cf2ece789f9f1d34`. The source links are [Mallob](https://github.com/domschrei/mallob/tree/b60a24f28ac75d3276ee1c6e4b32c21e7a4539de) and [Painless](https://github.com/lip6/painless/tree/31e6cf957cd2bb442b41f075cf2ece789f9f1d34).

## Evidence and limits

- Per-run stdout logs and machine-readable timing summaries are in [docker/](docker/).
- Run `python -B sat-search/results/sat_solver_portfolio_pilot_20261202/docker/check_models.py` from the repository root to recheck every input hash and SAT assignment.
- SynSat stdout, final CNFs, and checked DRUP proofs are retained in [inputs/](inputs/). The SynSat preparation and input-freezing steps are described in [prepare_inputs.ps1](prepare_inputs.ps1).
- The compact tracked record includes the seven frozen external-solver inputs in [instances/](instances/). Full generated traces and DRUP files remain in `inputs/` in this working copy.
- SAT assignments were checked as DIMACS assignments; this pilot did not separately decode them into circuits and run a truth-table checker.
- Neither parallel portfolio produced a checked UNSAT certificate in the tested invocation. Keep their UNSAT claims below proof-checked status.
- This is not the partial one-hot synthesis endpoint, nor a multicore or distributed-cluster benchmark. It does not show that these tools improve the larger research search.

One setup issue was caught before interpreting the data: the first Mallob build used a relative subprocess-dispatch path, so workers failed to launch. Those runs were discarded and overwritten. The reported Mallob measurements are from the rebuild with the absolute dispatcher path; the valid run logs show successful SAT workers and matching results.

# SynSat restart-diversification screen

## Question and change

This screen asks whether a Painless-inspired portfolio idea helps SynSat after rebuilding the synthesis CLI with the requested C++20 standard. SynSat already had an opt-in portfolio that varied CEGAR row seeds. The change adds `--portfolio-diversify-restarts`: worker 0 keeps the selected restart policy, while workers 1 and 2 use the other built-in policies. The default remains unchanged.

Painless’s four-worker portfolio also shares learned clauses. This screen did not add clause sharing. SynSat CEGAR workers can have different row sets, so a clause learned from one worker’s restricted formula is not automatically valid for another worker; proof logging would also need to justify imported clauses.

## Scope and settings

Seven complete 5-input functions from the earlier pilot were solved at fixed budgets in the free-NOT, two-input AND AIG basis. All rows were present (`--no-cegar`). Every run used the same C++20 executable and encoding flags, with a 60-second solver cap and `--check-proofs`. Instances ran serially. Each case has one single-worker run and one three-worker run.

| Target | Expected | Single wall / CPU (s) | Restart-diverse wall / CPU (s) | Wall ratio |
| --- | --- | ---: | ---: | ---: |
| read-once-07-k4 | SAT | 0.057 / 0.016 | 0.049 / 0.047 | 0.87x |
| hypergraph-07-below-k6 | UNSAT | 2.276 / 2.234 | 4.154 / 9.375 | 1.82x |
| hypergraph-07-at-minimum-k7 | SAT | 0.511 / 0.484 | 0.352 / 0.922 | 0.69x |
| graph-01-below-k7 | UNSAT | 26.315 / 26.203 | 55.730 / 140.172 | 2.12x |
| graph-01-at-minimum-k8 | SAT | 6.458 / 6.391 | 3.082 / 9.125 | 0.48x |
| comparator-07-below-k7 | UNSAT | 24.752 / 24.625 | 49.529 / 126.469 | 2.00x |
| comparator-07-at-minimum-k8 | SAT | 10.154 / 10.047 | 1.919 / 5.594 | 0.19x |

## Result

The three-worker restart portfolio was faster in wall time on all four SAT targets, though the easy read-once change was only 0.008 seconds. It was slower on all three UNSAT targets: 1.82x, 2.12x, and 2.00x wall time. Aggregate CPU use across the seven serial runs was about 4.17x the single-worker runs.

This is a mixed tradeoff, not a general improvement. Keep it opt-in: it can help SAT-heavy runs and costs CPU and time on these UNSAT instances. The screen does not justify changing SynSat’s default.

All 14 runs exited successfully. The six UNSAT invocations used SynSat’s `--check-proofs` path; proof files were not retained. The four SAT results came from full-row CNFs, but no independent circuit decoder was used.

## Limits and artifacts

This was one paired trial per target, on one four-core local host. The formula hashes were not exported; identical formula construction is inferred from identical inputs and flags with `--no-cegar`, where only worker count and restart policy differ. This screen did not rerun Painless and did not measure clause sharing or distributed scaling.

- [Manifest](manifest.json)
- [Runner](run_restart_screen.ps1)
- [Summary JSONL](summary.jsonl)
- Full stdout and stderr logs are in `runs/`.
- The C++20 build used MSVC 19.51.36263.0; its SHA-256 is recorded in the manifest.

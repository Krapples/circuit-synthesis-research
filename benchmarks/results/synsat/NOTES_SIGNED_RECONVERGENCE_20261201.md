# Signed reconvergence no-reapplication experiment

## Objective and mathematical rule

Implement the Sol-reviewed signed reconvergence exclusions for minimum AIG synthesis. Let two earlier producer gates form signed products (G=P\land B) and (H=Q\land C), where (P,Q) read the same source with either equal or opposite polarity. A later consumer reads both producer outputs.

- If the shared literals agree, exclude only the consumer reading both products positively: (G\land H=G\land C).
- If the shared literals oppose, exclude every consumer except the both-negative read: (G\land H=0), (G\land\neg H=G), and (\neg G\land H=H). Keep (\neg G\land\neg H) available.

The minimum-circuit argument is lexicographic: among minimum circuits choose one with least unfolded output-formula gate occurrences. Each excluded same-count rewrite substitutes a proper ancestor; constant folding removes a gate. The checked Sol review approved the six unconditional rewrite cases. A separate private-producer-reader case from the mathematical investigation is **not implemented** here.

## Implementation and scope

The opt-in `--signed-reconvergence-noreapply` rule lives in `synsat/synthesis/synthesis.cpp` and is disabled by default. It checks ordered producer gates, a later consumer, exactly one shared source fanin, actual selector slots, operation phases, and op-3 output complementation. Fixed-budget and topology-fence APIs reject this option; it is only valid for increasing minimum search.

For the three-bit truth-table operator representation, the four legal codes are `001`, `100`, `010`, and `111`. Their first two bits distinguish every operator; the allocator's odd-parity clauses determine the third. The current CNF uses two guarded clauses to force the sole allowed both-negative consumer code for opposite producer phases, and a two-bit mismatch to exclude the one reducible code for equal phases. One-hot mode retains the original exact mismatch clauses. Fresh Sol approved this compression after inspecting the implementation excerpts. The default remains off because measured solver performance is worse than frozen v1.

## Verification

- Release rebuild: `cmake --build build --config Release --target synsat_synth_cli synsat_test_solver_options` passed.
- Focused CTest: `ctest --test-dir build -C Release -R synsat_solver_options --output-on-failure` passed, 1/1.
- The focused test exhaustively checks the scalar rewrite identities, truth-table codeword prefix uniqueness and exclusion, increasing-minimum search, and fixed-budget rejection.
- Separate CLI comparison tested all 16 two-input truth tables under both one-hot and truth-table operator encodings: 32 baseline/treatment minimum comparisons, no mismatch.
- Sol's final implementation-only review approved the two-bit compression. This review does not certify the benchmark UNSAT rows.

## Benchmark

Three runs used the same 72 complete targets across seven families, one seed, 30-second external cap, and eight workers. The paired Percy baseline was reused. Each returned SAT witness was independently evaluated on every truth-table row. Solver UNSAT statuses are not DRUP-certified in these runs. Process-time totals sum per-target process time and are not elapsed wall time.

| SynSat treatment | SAT | UNKNOWN | v1 SATs lost | New solves | Process seconds sum | Paired geometric time ratio vs v1 |
|---|---:|---:|---:|---:|---:|---:|
| Frozen v1 | 40 | 32 | — | — | 1091.565 | 1.000 |
| Signed rule, exact consumer mismatches | 34 | 38 | 6 | 0 | 1270.341 | 2.370 |
| Opposite-phase two-clause factor | 34 | 38 | 6 | 0 | 1288.989 | 2.260 |
| Opposite and equal-phase two-bit compression | 35 | 37 | 5 | 0 | 1279.801 | 2.123 |

All treatment witnesses were independently verified (34, 34, and 35 respectively). Jointly solved targets used the same gate counts as v1. The final compression recovered one target relative to the earlier signed versions and reduced the paired geometric ratio, but the one-seed aggregate process sum remained about 17% above v1 and the treatment solved five fewer targets. Timing benefit is therefore open; there is no evidence for enabling the rule by default.

## Artifacts and decision

- Implementation: `synsat/synthesis/synthesis.cpp`, `synsat/synthesis/synthesis.hpp`, `synsat/synthesis/synthesis_cli.cpp`.
- Tests: `synsat/tests/test_solver_options.cpp`.
- Paired runner: `sat-search/experiments/percy_like_benchmark.py`.
- Results: `paired-n5n8-signed-noreapply-minimum-tablefile-cap30.jsonl`, `paired-n5n8-signed-noreapply-minimum-factored-tablefile-cap30.jsonl`, `paired-n5n8-signed-noreapply-minimum-two-bit-tablefile-cap30.jsonl`, and their manifests.
- Aggregate: [`benchmark-summary-n5n8-tablefile-cap30.json`](synsat_percy_frontend_parity_20261201/benchmark-summary-n5n8-tablefile-cap30.json) points to the final two-bit treatment.

Keep the compressed rule as an opt-in research experiment. Do not combine it with fixed-budget or topology-fence search. Reopen performance work only with matched repeated seeds or a more targeted structural corpus; do not infer benefit from the clause-count reduction alone.

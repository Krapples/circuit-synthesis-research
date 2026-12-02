# SynSat parallel proof-run investigation — 2026-12-02

## Scope and semantics

Unit `L-meta-124788` is the 6×6 partial table in `target.json`: 12 original row/column indicator inputs, 36 cared one-hot pairs, fan-in-at-most-two AND/OR/NOT, with at most one counted NOT. The 17-gate witness remains an upper bound; the minimum is open. The Sol-reviewed read-set argument gives a certified floor of 9 gates, so k=6 below is a performance/proof-pipeline diagnostic, not new evidence for the live k=9 frontier.

SynSat's 13-input relaxed table fixes auxiliary input `z` to 1 on every cared row. Its four binary operators include AND, `a ∧ ¬b`, `¬a ∧ b`, and OR. The 36-row table was checked against the target matrix: each row is `4096 + 2^i + 2^(6+j)` for `i,j∈[0,5]`, and all outputs match. Table SHA-256: `E92B7D8627FADD733BB8E64B4E4AC81690F380806F3A04FF418909A31D3C8521`.

Fresh Sol review of the actual source and constraints confirmed the UNSAT transfer for every budget `k≥1`: retain the original output's ancestors and remove gate identities; map the sole counted NOT `¬a` to the one relaxed gate `¬a ∧ z`; map identity/constant outputs with one relaxed gate where needed; then pad to exactly `k` with `p ∧ z`. The active encoding has distinct fanin indices, permits reuse of `z` because `--no-basic-noreapply` is set, and its colex/operator ordering admits this normalized order. `all_steps_used` is satisfied by the padding chain. For `k=0`, the free-constant edge case needs a separate argument; this run starts at `k≥1`. The relaxed operator set allows more than one negation, so a checked relaxed UNSAT proof is a sound lower bound for the original counted-NOT model. A SAT result in this relaxation would not transfer back.

Source evidence: `synsat/synthesis/synthesis.cpp:103-121,353-387,411-477,2128-2228`; `synsat/synthesis/synthesis.hpp:73`; `synsat/synthesis/synthesis_cli.cpp:412-413,563-573,666-710,838-967`; `synsat/cdcl/synsat.cpp:789-864`; `synsat/certificates/cube_certificate.hpp:11`.

## Fixed k=6 controls

All fixed-profile comparisons use the same target, seed, operator/cardinality/fanin settings, dynamic simulation variables, 8 cube workers, and exact budget 6. The baseline command shape was:

```text
synsat_synth_cli.exe --n 13 --table-file care-table-13input-relaxed.txt --start 6 --max 6 --seed S
  --cegar-order first --initial-rows 1 --cegar-refine single [--no-cegar]
  --cardinality sequential --operator-order percy --truth-table-ops --colex-fanins
  --no-basic-noreapply --dynamic-simulation-vars --cubes 8 --cube-depth 1
  [--blocking-literals] --proof-prefix STEM --proof-timing
```

`--symvar` was omitted: the proof-scope guard rejects it with Percy operator order. Requested cube depth 2 at this lifted size/budget is clamped by the 4096-cube cap: `153×136=20,808` exceeds the cap, so the effective depth is 1 with 153 covered cubes. Fixed comparisons therefore specify depth 1 explicitly. Seed 1 and seed 2 full-table runs generated the same counters and same CNF hash, while the CEGAR row sets differed; the seed-2 pair is a second observation, not evidence of a useful seed distribution.

| Mode | Seed | Rows | Vars / clauses | Conflicts | Decisions | Propagations | Solver `seconds` | Process wall |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Full table, DRUP, no blockers | 1 | 36 | 1595 / 88006 | 603601 | 1102217 | 68796943 | 13.741s | 14.042s |
| Full table, DRUP, no blockers | 2 | 36 | 1595 / 88006 | 603601 | 1102217 | 68796943 | 9.650s | 9.885s |
| CEGAR, DRUP | 1 | 22 | 1511 / 67874 | 402366 | 704948 | 43792097 | 25.178s | not captured |
| CEGAR, DRUP | 2 | 21 | 1505 / 66436 | 382129 | 664941 | 41737232 | 5.790s | 5.946s |
| Full table, DRUP, blockers | 1 | 36 | 1595 / 88006 | 596505 | 1087816 | 69058434 | 9.961s | 10.213s |
| Full table, DRUP, blockers | 2 | 36 | 1595 / 88006 | 596505 | 1087816 | 69058434 | 8.017s | 8.228s |

Full-table CNF SHA-256 is `3ACF0C547E5EFC79BE72125A0CEE381B737E253B11F889868CB22199FB212C1B`; seed-1 baseline, seed-2 baseline, and both blocking-literal CNFs match byte-for-byte. CEGAR uses a smaller but different CNF because it adds only its selected cared rows. On these two observations, full-table/CEGAR has no stable winner: CEGAR was slower than full-table in the seed-1 run and faster in seed 2. The row sequence materially changes the search.

Blocking literals changed only propagation, as confirmed by source audit: they add no clauses and have no DRUP/LRUP proof-mode restriction. The exact CNF hash is unchanged. Both seed-1 and seed-2 blocking runs reproduced identical search counters; compared with the full-table baseline, watcher clause fetches fell from `1,718,060,043` to `174,190,453` (89.9% fewer), with `1,554,469,864` blocker hits. Solver `seconds` improved 1.38× at seed 1 and 1.20× at seed 2. Conflicts fell 1.17%; propagations rose 0.38%. This is a promising propagation optimization, but only two runs on this one target.

## Proof production and checker scaling

All standalone checks below ran separately from search. This avoids attributing certificate-check time to CDCL.

| Artifact | Search/proof mode | Proof size | Certificate check |
|---|---|---:|---|
| `fulltable-d1-k6-drup-search.k6.drup` | Fixed full-table DRUP | 140,667,640 B | `synsat_drup_check`: refuted, 88,006 clauses, 603,738 lemmas, 489,453 deletions; 69.514s reported / 69.532s wall |
| `fulltable-d1-k6-drup-blocking.k6.drup` | Same CNF, blocking literals | 139,298,040 B | `synsat_drup_check`: refuted, 88,006 clauses, 596,642 lemmas, 477,687 deletions; 67.919s reported / 67.940s wall |
| `fulltable-d1-k6-lrup.k6.cube-lrup` | Full-table cube-LRUP | 542,728,322 B | `synsat_cube_check`: verified, 153 cubes; 27.873s |
| `fulltable-auto-k6-drupproof.k6.drup` | Adaptive DRUP | 38,838,934 B | `synsat_drup_check`: refuted, 88,006 clauses, 196,945 lemmas, 179,987 deletions; 8.525s |

The fixed LRUP run had exactly the same 36 rows, 1595 variables, 88006 clauses, conflicts, decisions, and propagations as the fixed DRUP run. SynSat checked 153 worker certificates in-process (sum 4.737s, max 1.002s); the independent package checker verified exhaustive coverage. The checker reports measure different proof formats, but they isolate the verifier from CDCL. LRUP's package was 3.86× larger than DRUP here, while its external cube checker was 2.49× faster than the standalone DRUP checker. This is one diagnostic instance, not a general ranking.

Blocking literals slightly shortened the proof (596,642 vs. 603,738 lemmas) and reduced its separate checker-reported time by 1.595s. Combining observed process and checker wall times gives 83.574s for the fixed DRUP run and 78.153s for the blocking run, about 6.5% lower in this sample; checker/cache variation is material, so retain this as a measured lead for broader testing rather than a settled global speedup.

## Adaptive partitioning

The built-in `--auto --auto-conflicts 20000` run used the same full-table target and k=6 encoding, proof output enabled. It tried `cubes6-d2`, `cubes6-d1`, `cubes11-d2`, `portfolio6`, and `single` in rounds. At k=6 the first two cube profiles reduce to the same effective depth-one partition. `portfolio6` won in round 2; all cube slices were still UNKNOWN then. Total process wall was 182.675s, with 1,181,670 aggregate conflicts, 1,752,018 decisions, and 150,443,778 propagations. The 38.8MB winning DRUP passed standalone checking in 8.525s (in-process proof checking reported 11.417s). This is much slower end-to-end than the fixed profile on this easy diagnostic budget and indicates duplicated adaptive work; do not use `--auto` as the default for this target without a deduplicated candidate set or evidence at the hard frontier.

## Actual frontier attempt and next work

Fresh Sol recommended one bounded actual-frontier trial using the checked fixed full-table blocking-literals settings. At k=9, seed 1, depth 1, `--no-cegar`, proof output and `--check-proofs`, the invocation reached its 300s external cap (301.209s wrapper elapsed). Stdout/stderr and proof artifacts remained empty. Status is UNKNOWN; k=9 remains open. This does not refute any circuit.

The prior 180s k=9 CEGAR attempt also produced no result. Keep the official lease active. Next, use a materially different proof-capable method at k=9 or a sound stronger structural bound; don't repeat this exact 300s configuration without a justified representation or strategy change. The already checked read-set floor continues to skip budgets 1–8.

## Reproduction artifacts

Raw JSONL, proof packages, CNFs, proof traces, checker logs, and stdout/stderr are in:

```text
sat-search/logs/l-meta-124788/synsat-matched-20261202/
```

Key run records: `fulltable-d1-k6-drup-search.stdout.jsonl`, `fulltable-d1-k6-lrup.stdout.jsonl`, `fulltable-d1-k6-drup-blocking.stdout.jsonl`, `fulltable-auto-k6-drupproof.stdout.jsonl`, `fulltable-d1-k6-seed2-drup.stdout.jsonl`, `cegar-initial1-k6-seed2-drup.stdout.jsonl`, `fulltable-d1-k6-seed2-blocking-drup.stdout.jsonl`, and `frontier-k9-fulltable-blocking-d1-drup.stdout.jsonl`.

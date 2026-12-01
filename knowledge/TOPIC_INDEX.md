# Topic index

Coverage state as of 2026-12-01. “Reviewed” means the linked note records the source scope and
whether full text was read; it does not mean every candidate paper in that topic is covered.

| Topic cluster | Coverage | Best starting point | Key result or current boundary |
|---|---|---|---|
| Certificate intersections, rank, rectangles, KW games | Reviewed; selected foundational sources | [Certificates and communication](papers/certificates-communication.md) | Read-once minterm/maxterm intersection and matrix-rank partition bounds are established ingredients; repository region decomposition and excess conversion remain a separate theorem to audit. |
| General circuit lower bounds, explicit functions, gate elimination | Reviewed; selected primary sources | [Circuit complexity foundations](papers/foundations.md) | ECCC 2026/260 Rev. 1 reports an explicit (4n-O(\log n)) lower bound in (B_2); basis distinctions and linear gate-elimination ceilings matter. |
| Gate-elimination rewriting and constructivity | Selected full-text preprint review | [Circuit complexity foundations](papers/foundations.md) | A 2026 preprint formalizes convergent rewrite systems for specified DeMorgan and AND/XOR bases, plus a constructive refuter for Schnorr's DeMorgan XOR bound; it records non-confluence only for its specified U2/B2 rewrite systems. |
| Explicit lower bounds for encoded SAT functions | High-priority preprint review; formal proof report not independently rebuilt | [Binary-encoded 3-SAT](papers/binary-encoded-3sat.md) | Yianni–Allahyar prove (17/7)n-O(n loglog n/log n) for a specified binary 3-SAT encoding in unrestricted B2; local encoding/model transfer remains unresolved. |
| MCSP, partial/complete synthesis, parameterized algorithms, sharing | Reviewed; selected primary sources | [Synthesis and FPT](papers/synthesis-fpt.md) | Complete-table FPT and partial-specification hardness can coexist; no reviewed publication subsumes the local complete-frontier algorithm. |
| SAT encodings, proof certificates, CDCL, Lean | Partially reviewed; proof-format and selected formalization sources | [SAT proof and formalization](topics/sat-proof-formalization.md) | Local exclusion evidence is DRUP/RUP; UNSAT certification does not validate the encoding-to-circuit semantic bridge. Lean and proof-complexity source audit remains open. |
| Lean circuit complexity and certified SAT bridges | Selected source-level audit; external builds not reproduced | [Lean formalization audit](papers/lean-formalization.md) | Wesonga reports a checked AC⁰ PARITY bound; another project has five source-level `sorry` holes; LRAT proves exact-CNF UNSAT and needs a formal synthesis bridge. |
| Monotone/read-once/read-k; formula complexity and shrinkage | Selected-source review | [Circuit complexity foundations](papers/foundations.md); [Certificates and communication](papers/certificates-communication.md) | Read-once identities and formula bounds do not transfer to arbitrary DAG circuits. Read-k coverage remains incomplete. |
| Functional decomposition, cofactor methods, multi-output synthesis, circuit DAG structure | Selected-source review | [Synthesis and FPT](papers/synthesis-fpt.md) | QBF and multi-output synthesis are model-specific; local cofactor/frontier constructions need explicit assumptions retained. |
| Rank, affine restrictions and algebraic degree | Partial | [Certificates and communication](papers/certificates-communication.md); [Circuit complexity foundations](papers/foundations.md) | Affine disperser lower bounds are covered; broader algebraic-rank literature remains queued. |
| Explicit SAT circuit lower bounds, pruning/propagation, solver algorithms | Partial | [SAT proof and formalization](topics/sat-proof-formalization.md) | Proof-system limits and local certificate checking are reviewed; mathematical propagation/pruning prior art is not yet surveyed comprehensively. |
| Existing PEqualNP mathematics | Repository comparison; external novelty unresolved | [SAT proof and formalization](topics/sat-proof-formalization.md) and linked local notes | Local lemmas have distinct model/evidence grades; external equivalence search remains open. |

Detailed individual source records are in [`papers/`](papers/) and [`bibliography.jsonl`](bibliography.jsonl).
Use deterministic retrieval with `python knowledge/search.py <terms...>`; compact theorem entries
are indexed in [`index.jsonl`](index.jsonl).

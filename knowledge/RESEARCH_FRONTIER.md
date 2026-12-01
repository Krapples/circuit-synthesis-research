# Literature research frontier

*Coordinator: Luna High. Checkpoint: 2026-12-01.*

## Current state

The active knowledge base now has selected, source-grounded reviews for circuit-complexity
foundations, certificate/communication methods, synthesis/MCSP/FPT, and SAT proof/formalization.
These are bounded literature passes, not claims of exhaustive topic closure. Full-text review,
abstract-only review, repository evidence, mathematical correctness, publication status, and novelty
remain explicitly separate in the notes and bibliography.

### Reviewed topic batches

1. **Certificate intersections, rank and communication.** See
   [`papers/certificates-communication.md`](papers/certificates-communication.md). Established
   ingredients include the read-once monotone intersection characterization, KW depth
   correspondence, Khrapchenko's formula bound, and rank ≤ disjoint rectangle partition. They do
   not alone establish the repository's regional decomposition or excess conversion. The local
   sharpness family remains a separate claim whose proof and exact model need their own audit.
2. **General lower bounds and gate elimination.** See
   [`papers/foundations.md`](papers/foundations.md). The current reviewed frontier includes the
   ECCC 2026/260 Rev. 1 explicit (4n-O(\log n)) result in (B_2), plus basis-specific earlier
   bounds, monotone lower-bound methods, formula shrinkage, and natural-proofs barriers. The 2026
   result is an ECCC report, not currently treated as peer-reviewed conference output.
3. **Synthesis and parameterization.** See [`papers/synthesis-fpt.md`](papers/synthesis-fpt.md).
   Complete truth-table FPT and partial-specification hardness are compatible because their input
   semantics differ. The repository's excess-parameterized complete-frontier algorithm and
   low-excess ladder have no matching source identified in this selected review; novelty remains
   open. The phrase “distinction-deficit FPT” is ambiguous locally: separate cofactor-diversity
   frontier state and affine certificate-space deficit until an exact reduction is pinned.
4. **SAT proof and formalization.** See
   [`topics/sat-proof-formalization.md`](topics/sat-proof-formalization.md). Selected reviews cover
   LRAT, GRAT, resolution width/size, a clause-learning paper, a Lean PARITY preprint, and local
   PEqualNP comparisons. Local checked exclusions evidenced in the reviewed code use DRUP/RUP.
   Certificate validity does not establish encoding-to-circuit correctness.
5. **Lean formalization audit.** See [`papers/lean-formalization.md`](papers/lean-formalization.md).
   Source-level audits now distinguish a paper-reported Lean-checked theorem, projects with
   identified unfinished proofs, and a verified CNF checker from a formal synthesis bridge.
   External builds remain open.
6. **Functional decomposition and multi-output/DAG structure.** See
   [`papers/multioutput-dag-decomposition.md`](papers/multioutput-dag-decomposition.md).
   Cofactor classes, BDD cuts, common decomposition functions and fanout-free enumeration supply
   useful structure, but their interface/formula/LUT objectives differ from unrestricted shared-DAG
   gate count and the local excess parameter.
7. **SAT encodings, symmetry, pruning, and CDCL.** See
   [`papers/sat-encoding-pruning.md`](papers/sat-encoding-pruning.md). A sound reduction needs an
   explicit guarantee—model preservation, satisfiability preservation with reconstruction,
   one-representative-per-orbit, or only search guidance. A checked UNSAT trace remains a theorem
   about the exact CNF; symmetry-group and resolution-width results have specific assumptions and
   do not automatically characterize local synthesis solvers.

## Remaining research queue

Machine-readable status and topic IDs are maintained in [`research_queue.json`](research_queue.json).
The next critical-path passes are:

1. Audit the exact repository parameter intended by “distinction-deficit FPT,” then search
   parameterized circuit complexity, residual-function/cofactor algorithms, read-k/read-once
   decompositions, and communication-state methods under that exact definition.
2. Audit complete-frontier FPT and affine completion proofs against their local definitions and
   nearest literature; distinguish fixed-excess classification from FPT with (2^m)-table input.
3. Survey low-excess/fanout/sharing structure, circuit excess measures, bounded-occurrence and
   DAG/treewidth decompositions; explicitly test whether formula and fanout-free results transfer.
4. Review regional certificate decomposition, rank-tight construction, and recursive elimination
   bounds source by source; search equivalent minterm/maxterm, biclique, signed-rank, and rectangle
   partition formulations.
5. Complete SAT coverage: exact synthesis encodings and symmetry breaking, mathematical
   propagation/pruning, CDCL proof systems, proof-producing solvers, and explicit lower bounds for
   circuit synthesis CNFs. Keep encoded-instance UNSAT bounds distinct from semantic circuit bounds.
6. Audit Lean circuit-complexity projects and source dependencies, then identify reusable verified
   definitions/lemmas without importing their results across incompatible circuit models.
7. Search PEqualNP mathematics by equivalent formulations and citation chains; maintain
   correctness, publication, and novelty classifications separately.
8. Cross-topic consolidation: check every active theorem against repository models, resolve
   inconsistent statements, archive superseded notes, add direct theorem references and coverage
   gaps, then perform deterministic-index and bibliography validation.

## Current high-value findings and boundaries

- Rank is a lower bound on a disjoint rectangle partition because each rectangle indicator has
  rank at most one. It is not an equality in general and should not be swapped with Boolean rank,
  rectangle covers, or signed rank.
- KW game depth concerns formula/circuit depth; it is not a direct shared-DAG gate-count theorem.
- The repository's regional port/rank/excess argument combines classical facts with a new local
  conversion step. External sources found in the current review do not prove that combination.
- Explicit lower bounds are basis-sensitive. Keep unrestricted (B_2), (U_2), De Morgan,
  monotone, counted-NOT and free-NOT gate costs separate.
- For FPT synthesis the truth-table size (L=2^m) is the input scale. A bound
  (g(s)L^{O(1)}) has fixed-parameter status only if the polynomial exponent is independent of
  the excess (s); partial labels do not satisfy the same complete-function semantics.
- SAT proof checking is a narrow assurance layer: exact CNF provenance, checker correctness and
  the semantic circuit-encoding bridge are separate obligations.
- Yianni–Allahyar's 2026 preprint gives a \(17/7\cdot n-o(n)\) lower bound for its specified
  binary 3-SAT encoding in unrestricted \(B_2\), with weighted gate elimination, robust cofactors,
  degree accounting, and a reported Lean proof. This is direct prior art for SAT-family
  gate-elimination arguments, while exact comparison with local PEqualNP languages remains open.
  An independent full-text/archive review confirmed the separate models and checksum-matched the
  Zenodo proof package, but did not run Lean or prove a size-controlled encoding reduction; the two
  lower bounds remain incomparable.

## Retrieval and progress protocol

Use [`TOPIC_INDEX.md`](TOPIC_INDEX.md) for entry points and `python knowledge/search.py <terms...>`
for deterministic local retrieval. Source PDFs are linked, not copied. Search queries, review
levels and reference trails are stored in individual notes; do not repeat settled searches without
a stated new question. On resume, inspect this frontier and `research_queue.json`, take the first
pending dependency-free topic, and update its status and evidence paths before switching topics.

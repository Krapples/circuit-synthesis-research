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
   open. Ilango's exact partial-to-total formula-size identity gives a useful completion pattern, but
   its De Morgan leaf measure and added variables do not transfer to shared-DAG excess. The phrase
   “distinction-deficit FPT” is ambiguous locally: separate cofactor-diversity frontier state and
   affine certificate-space deficit until an exact reduction is pinned.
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
   gate count and the local excess parameter. The IWLS 2023 SAT resynthesis method exactly encodes
   local replacements through Boolean care relations; its window variant uses a level condition to
   preserve acyclicity but intentionally loses some global don't-cares for efficiency.
7. **SAT encodings, symmetry, pruning, and CDCL.** See
   [`papers/sat-encoding-pruning.md`](papers/sat-encoding-pruning.md). A sound reduction needs an
   explicit guarantee—model preservation, satisfiability preservation with reconstruction,
   one-representative-per-orbit, or only search guidance. A checked UNSAT trace remains a theorem
   about the exact CNF; symmetry-group and resolution-width results have specific assumptions and
   do not automatically characterize local synthesis solvers.
8. **Independent regional-port prior-art review.** See
   [`reviews/regional-port-bound-prior-art.md`](reviews/regional-port-bound-prior-art.md) and the
   [monotone-KW slack equivalence audit](reviews/certificate-rank-alternative-formulations-luna-followup.md).
   The global matrix `H[S,T]=|S∩T|−1` is exactly the minterm/maxterm submatrix of Göös–Jain–Watson's
   monotone-KW `#∃−1` slack matrix. Nonnegative rank connects it to communication/extension
   complexity, but does not imply the ordinary-rank `3e−1` upper bound or the regional `D` port
   partition. No reviewed source gives the repository's projected matrix plus DAG-excess aggregation.
   The rank-tight family only shows equality for the selected rank invariant; stronger port constraints
   remain possible.
9. **Exact synthesis reference encodings.** See
   [`papers/exact-synthesis-reference-encodings.md`](papers/exact-synthesis-reference-encodings.md).
   SAT/SMT encodings, NPN classification, MIG objectives, and topology families are reviewed with
   completeness boundaries. Restricted-topology UNSAT is not unrestricted lower-bound evidence
   without a coverage theorem.
10. **Parameterized circuit structure.** See
    [`papers/circuit-parameterized-structure.md`](papers/circuit-parameterized-structure.md).
    Treewidth/pathwidth/clique-width compilation of a given circuit is separated from synthesis
    parameterized by local edge excess. The frontier cofactor bound remains a local derived state
    bound.
11. **MCSP variants and recent conditional hardness.** See
    [`papers/mcsp-variants-and-hardness.md`](papers/mcsp-variants-and-hardness.md). Partial tables,
    formula leaves, explicit total tables, implicit samplers, and their ETH/cryptographic reductions
    are kept distinct. No reviewed result transfers directly to the PEqualNP SAT-string language.
12. **Recent explicit lower bounds.** See
    [`papers/recent-explicit-lower-bounds.md`](papers/recent-explicit-lower-bounds.md). Current
    ECCC reports give a 4n−O(log n) B₂ lower bound by parameterized gate elimination and near-log
    NOT thresholds for monotone families; both are technical reports, not classified as peer-reviewed.
13. **Monotone formula and read-k results.** See
    [`papers/monotone-readk-literature.md`](papers/monotone-readk-literature.md). Formula leaf
    occurrence, Jukna's semantic shadow degree, and circuit-DAG fan-out/excess must remain separate.
    Huang proved the sensitivity conjecture for all Boolean functions; Bafna et al.'s earlier
    regular read-k results remain useful where their sharper class-specific exponents apply.
14. **CDCL proof complexity.** See [`papers/cdcl-proof-complexity.md`](papers/cdcl-proof-complexity.md).
    Restart-enabled p-simulation, bounded-width algorithms, merge-resolution overhead and
    resolution size-width apply to proof systems; they do not directly prove circuit-size lower bounds.
15. **Communication-matrix decompositions.** See
    [`papers/communication-matrix-decompositions.md`](papers/communication-matrix-decompositions.md).
    Exact binary rank, rectangle partitions, Boolean/nonnegative/fractional ranks, and signed or
    approximate factorizations have distinct inequalities. Only valid lower bounds on the exact
    local partition number transfer to the local port count; communication depth does not.
16. **Shared multi-output decomposition.** See
    [`papers/shared-multioutput-decomposition-prior-art.md`](papers/shared-multioutput-decomposition-prior-art.md).
    Curtis's fixed-partition criterion and Scholl–Molitor/Wurth shared-interface theorems count
    cofactor codes or subfunctions, not total shared gate-DAG size. Ashenhurst's primary statement
    remains open because the scan could not be fetched.
17. **Rank-tight family equivalence search.** See
    [`reviews/rank-tight-family-equivalence-audit.md`](reviews/rank-tight-family-equivalence-audit.md).
    Monotone KW rectangle-DAGs characterize circuit size, but no local matrix/excess conversion or
    family match was found. A close AIG preprint is withdrawn and false and is excluded as evidence.
18. **Algebraic restrictions and formula shrinkage.** See
    [`papers/algebraic-restrictions-and-formula-shrinkage.md`](papers/algebraic-restrictions-and-formula-shrinkage.md).
    Degree-minus-one is a multiplicative-complexity lower bound, affine dispersers are a
    nontriviality condition for gate elimination, and Håstad/Tal shrinkage is for De Morgan trees;
    none transfers automatically to shared DAG gate count or the repository's rational hulls.
19. **Gate-elimination lineage and model-matched prior art.** See
    [`papers/gate-elimination-lineage.md`](papers/gate-elimination-lineage.md) and
    [`reviews/pequalnp-prior-art-audit.md`](reviews/pequalnp-prior-art-audit.md). The local
    XNOR-conjunction bound `4q−1` matches Wegener's established equality-test theorem in `U₂`;
    its local Lean contribution is a model/formalization result. Recent affine-disperser results
    improve generic lower-bound coefficients, but no encoding-preserving transfer to the local
    SAT parser was established.
20. **Low-excess synthesis prior art.** See
    [`reviews/low-excess-synthesis-prior-art.md`](reviews/low-excess-synthesis-prior-art.md).
    Under the stated connected, trimmed, fan-in-two multigraph conventions, `B−m+1` is the
    undirected cycle rank and total fan-out surplus. This identity does not itself imply an
    excess-FPT synthesis theorem; the local excess-three classification remains prototype-level.
21. **Partial-function synthesis and MCSP.** See
    [`reviews/partial-function-synthesis-prior-art.md`](reviews/partial-function-synthesis-prior-art.md).
    Sparse labeled examples, full ternary partial tables, and complete truth tables have different
    input lengths and semantics. Published Partial-MCSP hardness is relevant to sparse local
    synthesis, but does not contradict the complete-table excess-FPT result; the local monotone
    zero-sharing endpoint remains subject to an independent proof audit.
22. **SAT synthesis encoding lower bounds.** See
    [`reviews/synthesis-encoding-lower-bounds-prior-art.md`](reviews/synthesis-encoding-lower-bounds-prior-art.md).
    A checked UNSAT trace proves a circuit-size exclusion only after a complete and sound
    CNF-to-circuit correspondence for every circuit in the pinned size/model class. CNF clause
    count, proof size, solver time, and semantic gate count are separate measures.
23. **Sound pruning and propagation in exact synthesis.** See
    [`reviews/synthesis-pruning-propagation-prior-art.md`](reviews/synthesis-pruning-propagation-prior-art.md).
    SAT-DAG encodings, Boolean-chain normalization, bounded-DNF CEGAR, and context-aware local
    replacement supply distinct methods. Their soundness assumptions do not automatically cover
    SynSat's AIG/free-complement or counted-NOT encodings; local opt-in pruning flags still need
    per-rule proof obligations.
24. **Read-once/read-k versus DAG excess.** See
    [`reviews/readk-model-transfer-audit.md`](reviews/readk-model-transfer-audit.md). The
    minterm/maxterm intersection-one theorem is a complete monotone tree baseline; formula
    readability and Jukna's semantic shadow-degree read-k do not currently transfer to local
    excess or regional certificate-port rank. A repeated-squaring DAG rules out an unqualified
    excess-to-shadow-degree bound for arbitrary descriptions.
25. **Circuit-DAG parameter equivalences.** See
    [`reviews/circuit-dag-parameter-equivalence-audit.md`](reviews/circuit-dag-parameter-equivalence-audit.md).
    With the local trimmed connected fan-in-two multigraph convention, excess equals cycle rank
    and fan-out surplus; a one-endpoint-per-chord argument gives treewidth ≤e+1 (tightening the
    earlier loose 2e+1 corollary). Pathwidth and tree-depth remain unbounded even at e=0.
26. **Local rank and regional proof obligations.** See
    [`reviews/certificate-rank-local-proof-audit.md`](reviews/certificate-rank-local-proof-audit.md).
    The audit records where the rank, residual-port partition, global aggregation and guarded
    sharpness argument live. Finite checks are bounded evidence; no corresponding Lean theorem or
    all-e symbolic construction proof was located in the repository.
27. **Ashenhurst functional decomposition.** See
    [`reviews/ashenhurst-primary-source-audit.md`](reviews/ashenhurst-primary-source-audit.md).
    The original 1959 scan proves the fixed-partition simple decomposition criterion: one helper
    exists exactly when there are at most two distinct cofactor columns. Curtis's multi-helper
    extension yields a fixed-interface bit count, not a gate-optimality or excess-FPT result.
28. **Critical complete-frontier runtime audit.** See
    [`reviews/complete-frontier-local-proof-audit.md`](reviews/complete-frontier-local-proof-audit.md).
    The repository note claims `g(s)L^{O(1)}`, but the implementation iterates subsets of unused
    primaries at as many as O(s) provider stages, with a raw potential factor `L^{O(s)}`. The
    reviewed implementation/proof sketch does not demonstrate a fixed exponent in L. This leaves
    the implementation-level FPT runtime and general circuit-to-state completeness open; it does
    not refute a separate abstract proof. Keep the local grade unchanged pending mathematical
    resolution.
29. **Proof-producing SAT and pseudo-Boolean certificates.** See
    [`reviews/proof-producing-sat-certificate-systems.md`](reviews/proof-producing-sat-certificate-systems.md).
    DRUP/RUP, RAT-capable DRAT, FRAT-to-LRAT, VeriPB/CakePB and PBLean have distinct log formats,
    checkers and trust paths. Each establishes a statement about its exact CNF/PB instance; none
    removes the need for a complete circuit-encoding theorem.
30. **Post-Tal formula shrinkage and DAG transfer.** See
    [`reviews/post-tal-shrinkage-and-dag-transfer.md`](reviews/post-tal-shrinkage-and-dag-transfer.md).
    Formula-aware high-probability restrictions, fixing/hiding projections, DNF/decision-list
    shrinkage and comparator-circuit wire reduction use distinct models/distributions. The bounded
    search found no arbitrary binary-DAG shrinkage theorem in local excess; this remains a research
    question, not a no-result claim.
31. **Local sparse monotone zero-sharing hardness.** See
    [`reviews/partial-monotone-zero-sharing-local-proof-audit.md`](reviews/partial-monotone-zero-sharing-local-proof-audit.md).
    The audit traces the hypergraph two-coloring reduction, sparse labels, mandatory inputs, exact
    hitting number and gate budget. It records the internal proof obligations separately from finite
    completion tests; a proof grade upgrade still requires an independent proof check.
32. **PEqualNP upstream theorem provenance.** See
    [`reviews/pequalnp-upstream-provenance-audit.md`](reviews/pequalnp-upstream-provenance-audit.md).
    The external helper source resolves to commit `d9f1ea2300fb989bcc5a183cc7a06e2dfaad0859`;
    `fix_many` requires quantified prefix-pivotality hypotheses, and external L-clb-041/L037 must
    not be confused with similarly named `MetaComplexity` declarations. The 4q−1 local equality
    bound matches Wegener's published U₂ theorem, subject to a local model correspondence.
33. **Focused 2024–2026 explicit lower-bound census.** See
    [`reviews/2024-2026-explicit-circuit-lower-bound-census.md`](reviews/2024-2026-explicit-circuit-lower-bound-census.md).
    The latest reviewed full-B₂ explicit P-function result is ECCC TR26-260 Rev. 1 at
    `4n−O(log n)`; the census separately records encoding-specific binary 3-SAT, counted-NOT,
    monotone, depth/wire, high-complexity-class, conditional, and disjunctive results. It is a
    focused—not exhaustive—recent-work pass, and source-level theorem review is not an independent
    proof audit.
34. **Local PEqualNP 6Q proof chain.** See
    [`reviews/pequalnp-local-sat-string-proof-audit.md`](reviews/pequalnp-local-sat-string-proof-audit.md).
    The source trace connects the exact parser identity, external counted-NOT to local free-NOT
    translation, L037 full-support premise, and 6Q restriction arithmetic. Build/axiom evidence is
    transcribed from repository notes and was not rerun; the external theorem and local composition
    remain separate claims.
35. **Lean circuit-complexity project provenance.** See
    [`reviews/lean-circuit-formalization-provenance-audit.md`](reviews/lean-circuit-formalization-provenance-audit.md).
    Wesonga's arXiv v1 and source SHA provenance were refreshed; paper-reported checking is still
    distinct from an independent build or axiom closure. Empirical Circuit Complexity metadata and
    the theorem dependency of five reported `sorry` holes remain unresolved.
36. **SynSat full no-reapplication model audit.** See
    [`reviews/synsat-no-reapplication-model-audit.md`](reviews/synsat-no-reapplication-model-audit.md).
    Under the four-operation model, reusing one input of an earlier gate composes to a supported
    operation on the original pair, a projection, or zero. This supports a derived minimum-search
    normal form; exact-budget preservation, `symvar` proof compatibility, and the monotone/full
    option path remain separate open obligations.
37. **Explicit SAT bounds and representation measures.** See
    [`reviews/explicit-sat-lower-bounds-and-encoding.md`](reviews/explicit-sat-lower-bounds-and-encoding.md).
    Parity existential-CNF bounds, general CNF-encoding upper bounds, AtMostOne clause lower
    bounds, BVA transformation limits, semantic SAT-language circuit size, and proof length are
    distinct measures. No reviewed encoding theorem transfers directly to local B₂ size.
38. **Exact-synthesis topology coverage and symmetry.** See
    [`reviews/synthesis-encoding-symmetry-topology-audit.md`](reviews/synthesis-encoding-symmetry-topology-audit.md).
    All fence families cover DAGs under the cited leveling convention, but selected families and
    optional fanout/dependency restrictions need their own coverage proof. Symmetry with auxiliary
    variables must retain an extension for each semantic orbit; local filter combinations remain
    open.
39. **Formal proof replay and the semantic bridge.** See
    [`reviews/formalization-proof-replay-prior-art.md`](reviews/formalization-proof-replay-prior-art.md).
    Lean LRAT import, verified GRAT checking and composed SAT/algebraic proofs certify their exact
    parsed CNFs or arithmetic circuits. A local synthesis lower bound still needs a formal theorem
    that its encoding covers every target circuit and preserves the intended size/basis.
40. **Random restrictions for shared DAGs.** See
    [`reviews/bounded-dag-random-restriction-research.md`](reviews/bounded-dag-random-restriction-research.md).
    Håstad and later projection shrinkage are formula results; comparator circuits have a distinct
    bounded-fan-out wire shrinkage theorem. An excess-sensitive minimum-DAG shrinkage bound remains
    an open research question, not a literature nonexistence claim.
41. **Coverage audit across all 28 research topics.** See
    [`reviews/coverage-audit-all-28-topics.md`](reviews/coverage-audit-all-28-topics.md).
    Every topic is mapped to its current starting note, strongest reusable result, and specific
    unresolved obligation. No topic is called exhaustive; local symbolic proof gaps are separated
    from missing literature coverage.
42. **Cross-topic novelty audit of major local claims.** See
    [`reviews/cross-topic-novelty-and-coverage-audit.md`](reviews/cross-topic-novelty-and-coverage-audit.md).
    Certificate rank/sharpness, distinction-deficit FPT, low-excess synthesis, regional ports,
    gate elimination, PEqualNP SAT-string results, and SynSat pruning are classified separately by
    local proof status, nearest prior art, and unresolved novelty. No unproved result is called
    original.
43. **Certificate-intersection second-pass equivalence search.** See
    [`reviews/certificate-intersection-second-pass.md`](reviews/certificate-intersection-second-pass.md).
    Sokolov's CSR 2017 Theorem 3.2 gives a dag-like Boolean communication-game characterization
    of Boolean circuit size and an exact monotone-game/monotone-circuit size correspondence. This
    corrects any claim that KW methods have only tree/depth forms. It still does not yield the local
    projected matrix, port partition, or excess bound.
44. **Shared multi-output synthesis second pass.** See
    [`reviews/multioutput-synthesis-second-pass.md`](reviews/multioutput-synthesis-second-pass.md).
    Restricted BSTSO gate-count hardness, QBF exact Boolean-chain synthesis with shared outputs,
    and fixed-grid MINLP are prior art for distinct models and objectives. None establishes an
    unrestricted shared-DAG theorem parameterized by the local excess.
45. **Distinction-deficit FPT second pass.** See
    [`reviews/distinction-deficit-second-pass.md`](reviews/distinction-deficit-second-pass.md).
    Carmosino–Dang–Jackman give polynomial-time solvability for a promised simple extension of
    XOR under enumerability and bounded-fan-out conditions on optimal base circuits. Capelli et
    al. compile a supplied bounded-treewidth circuit to a TDD. Neither result proves synthesis
    from an arbitrary complete table parameterized by local excess. The local frontier runtime
    exponent and circuit-to-state completeness remain unresolved.
46. **Read-once recognition and readability second pass.** See
    [`reviews/readk-formula-second-pass.md`](reviews/readk-formula-second-pass.md). Read-once
    function recognition is coNP-complete for specified depth-three read-two monotone formulas,
    while a structured read-once CNF/DNF combination with variable coverage is polynomially
    recognizable. Readability bounds for structured DNF reduce formula leaf occurrences and do
    not bound shared DAG gate count.
47. **Proof-producing SAT symmetry second pass.** See
    [`reviews/sat-pruning-second-pass.md`](reviews/sat-pruning-second-pass.md). Schreier–Sims
    orbit cuts have equisatisfiability and short sr-proof guarantees for supplied CNF automorphisms.
    A circuit-synthesis application still needs full encoding symmetry, topology coverage, and a
    same-function/cost extraction map.
48. **Monotone lower bounds through 2026.** See
    [`reviews/monotone-lowerbounds-second-pass.md`](reviews/monotone-lowerbounds-second-pass.md).
    Robust and matching sunflowers strengthen monotone CLIQUE and bipartite matching lower bounds;
    the strongest reviewed matching theorem is \(2^{n^{1/3-o(1)}}\) gates for an \(n\times n\)
    bipartite adjacency matrix. These distributional AND/OR arguments do not prove the local
    certificate-port rank/excess theorem or transfer to general B₂ circuits.
49. **ε-sensitive nonnegative rank and Boolean circuit size.** See
    [`reviews/signed-rank-second-pass.md`](reviews/signed-rank-second-pass.md) and
    [`papers/communication-matrix-decompositions.md`](papers/communication-matrix-decompositions.md).
    Hrubeš's ECCC TR19-034 Rev.1 Theorem 3 relates Boolean circuit size to the minimum
    nonnegative rank of an ε-shifted Hamming-distance matrix on rejecting/accepting inputs. Its
    positive matrix, uniform ε perturbation, and polyhedral separation model differ from the local
    zero/one certificate matrix; it gives no port or excess inequality.
50. **Multi-output fanout boundaries.** See
    [`reviews/multioutput-boundedfanout-second-pass.md`](reviews/multioutput-boundedfanout-second-pass.md).
    The Hoover–Klawe–Pippenger conversion and fixed-network fanout-repair ILP are prior art for
    bounded fanout/output-load accounting, but do not optimize over Boolean decompositions or
    establish multi-output excess-FPT. The fanout-conversion size convention must be matched
    before using its numerical bound.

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
8. Finish active passes on synthesis pruning/propagation, read-k transfer, and circuit-DAG
   parameter equivalences; independently audit the local zero-sharing partial-label and
   complete-frontier proof arguments before assigning stronger evidence grades.
9. Cross-topic consolidation: check every active theorem against repository models, resolve
   inconsistent statements, archive superseded notes, add direct theorem references and coverage
   gaps, then perform deterministic-index and bibliography validation.

## Current high-value findings and boundaries

- Rank is a lower bound on a disjoint rectangle partition because each rectangle indicator has
  rank at most one. It is not an equality in general and should not be swapped with Boolean rank,
  rectangle covers, or signed rank.
- Tree-like KW depth concerns formula/circuit depth. Sokolov's dag-like Boolean communication game
  gives a separate circuit-size characterization, but neither version proves the local residual
  port-partition or excess aggregation theorem.
- The repository's regional port/rank/excess argument combines classical facts with a new local
  conversion step. External sources found in the current review do not prove that combination.
- Explicit lower bounds are basis-sensitive. Keep unrestricted (B_2), (U_2), De Morgan,
  monotone, counted-NOT and free-NOT gate costs separate.
- Selected 2026 gate-elimination proofs can be run as algorithms: the Constructive Separations
  preprint gives a B₂ affine-subspace refuter below σ(C)+η(C)<4(n-d), a De Morgan MUX refuter,
  and an exact-size checker for parity using its rigid optimum-circuit characterization. This
  constructivity does not improve the size bounds; the affine target separation uses an NP oracle,
  and none transfers to the local SAT-string target without a cost-/promise-preserving map. See
  [`constructive gate-elimination review`](reviews/constructive-gate-elimination-second-pass.md).
- For FPT synthesis the truth-table size (L=2^m) is the input scale. A bound
  (g(s)L^{O(1)}) has fixed-parameter status only if the polynomial exponent is independent of
  the excess (s); partial labels do not satisfy the same complete-function semantics.
- Classical (N(f)=\sum_{A\subseteq X}N(f,A)), the total number of residual subfunctions over
  every variable subset, is distinct from one-order OBDD width, one frontier's cofactor diversity,
  affine certificate deficit, and edge excess. Szegedy's thesis reports Uhlig's linear-size-class
  characterization (N(f)=O(2^m)\Rightarrow B=O(m)), but not a bound on exact excess or FPT time.
  Uhlig's 1991 result, restated by Jukna, also shows about (3^m) subfunctions can coexist with
  about (2m) gates and logarithmic depth. See
  [`distinction equivalents`](reviews/distinction-deficit-equivalent-formulations-batch.md).
- The Exact-SAT (O(n^2))-bit generalized-kernel upper bound and conditional matching exponent
  lower bound apply to unbounded-width exact-one SAT instances. They do not lower-bound candidate
  synthesis CNF clauses, existential function encodings, semantic circuit gates, or proof length.
  See [`Exact-SAT kernel boundary`](reviews/synthesis-encoding-lower-bounds-second-pass.md).
- Propagation-complete AtMostOne encodings have clause counts (2n+\Theta(\sqrt n)): SAT 2026
  gives a matching-order unconditional lower bound even without PC and a near-matching PC
  construction. This constrains the cardinality subconstraint's encoding only. PC strengthens unit
  propagation on its designated input literals; it does not certify that an exact-synthesis branch
  or circuit family can be pruned. See [`PC encoding review`](reviews/synthesis-propagation-second-pass.md).
- Morse's 2026 preprint states and reports Lean verification of exact (MC_\wedge(Mul_4)=9)
  for unrestricted XOR–AND circuits with nonlinear feedback. The proof's defect-budget and
  gate-role analysis may suggest a method, but its charged/free operations differ from local
  synthesis models; no cost transfer follows. Pinned build/axioms and third-party replay were
  reported but not independently rerun. See
  [`Lean circuit-complexity second pass`](reviews/lean-circuit-complexity-second-pass.md).
- New proof-system boundary: randomly reordered parity/Tseitin contradictions have exponential
  ordinary Resolution lower bounds yet O(n log n)-line DRAT-minus proofs; SoS bounds for
  `Circuit_s(f)` and `Res(+)`/parity-aware CDCL(+) simulations concern still other proof systems.
  None transfers to local synthesis CNFs without an encoding and proof-system reduction. See
  [`CDCL synthesis proof-complexity pass`](reviews/cdcl-synthesis-proof-complexity-second-pass.md).
- SAT proof checking is a narrow assurance layer: exact CNF provenance, checker correctness and
  the semantic circuit-encoding bridge are separate obligations.
- New bounded-DAG transfer: for a trimmed connected fan-in-two witness of excess (e=B-m+1),
  the cycle-space path count gives a derived formula unfolding of (O((m+B+q)2^e)). Tal's
  formula shrinkage theorem then yields an expected restricted-DAG upper bound, but with this
  explicit exponential unsharing factor; no native DAG shrinkage exponent or preservation of
  restricted-circuit excess follows. See [`bounded-DAG transfer`](reviews/bounded-dag-literature-batch.md).
- For proof-producing synthesis exclusions, operational DRAT and specified DRAT accept different
  trace sets, but the reviewed source proves operationally accepted refutations still imply UNSAT.
  FRAT lowers elaboration overhead empirically; neither proof format establishes that a synthesis
  CNF represents all legal circuits. Keep checker soundness, circuit-to-model coverage,
  model-to-circuit extraction, and optimum coverage as separate obligations. See
  [`proof-SAT batch`](reviews/proof-sat-verification-literature-batch.md).
- The withdrawn Unit Gap paper's correction gives a parity-of-three counterexample in its
  AND-counted AIG/free-edge-inversion model. This invalidates that theorem as stated, but not the
  repository's distinct excess (B-m+1), distinction-deficit FPT, or local gate-elimination
  results; no one-gate-cost equivalence to U₂ is assumed. See
  [`withdrawal audit`](reviews/unit-gap-withdrawal-and-local-consequences.md).
- Hoover–Klawe–Pippenger support a qualitative constant-factor fanout reduction in their abstract.
  A later textbook's quoted (3S-2n) bound is inconsistent with ordinary gate count on the
  one-AND, two-input instance, so the numeric expression and convention remain unresolved. Do
  not use it in local gate/excess comparisons. See
  [`bounded-fanout audit`](reviews/multioutput-boundedfanout-second-pass.md).
- Yianni–Allahyar's 2026 preprint gives a \(17/7\cdot n-o(n)\) lower bound for its specified
  binary 3-SAT encoding in unrestricted \(B_2\), with weighted gate elimination, robust cofactors,
  degree accounting, and a reported Lean proof. This is direct prior art for SAT-family
  gate-elimination arguments, while exact comparison with local PEqualNP languages remains open.
  An independent full-text/archive review confirmed the separate models and checksum-matched the
  Zenodo proof package, but did not run Lean or prove a size-controlled encoding reduction; the two
  lower bounds remain incomparable.
- Signed-rank results are now checked against the local port model: Paturi–Simon identifies sign-rank
  with UPP communication, and AC⁰ sign-rank lower bounds apply to specific Alice/Bob matrices. For
  the local completed matrix, `signrank(2D−J) ≤ rank(D)+1 ≤ p+1`; this cannot strengthen a real-rank
  bound on the same `D` or supply the missing port partition, regional aggregation, or `3e−1` theorem.
  See [`signed-matrix follow-up`](reviews/signed-matrix-decomposition-luna-followup.md).
- Arpe–Manthey's Min-AC Theorem 16 gives an optimum-preserving kernel of at most `k·2^k` monomial
  incidences and deterministic FPT time by the number `k` of specified positive AND outputs. This
  is a useful output-incidence compression pattern, not an excess-FPT result for complete truth
  tables. See [`Min-AC follow-up`](reviews/excess-fpt-priorart-luna-followup.md).
- Gate-elimination comparisons now state the residual invariant explicitly: Schnorr's parity debit
  is function- and basis-specific; GHKK limits a specified substitution/potential framework on
  composed families; constructive refuters and convergent rewriting change proof/algorithm form,
  not the local `fix_many` saving. See [`gate-elimination follow-up`](reviews/gate-elimination-luna-followup.md).
- Formula/comparator shrinkage remains outside arbitrary shared DAGs. Tal can be applied after the
  local cycle-rank unfolding, but the result pays `2^e` in formula size; no reviewed source gives a
  native excess-sensitive DAG shrinkage theorem. See [`DAG shrinkage follow-up`](reviews/bounded-dag-shrinkage-luna-followup.md).
- Lokam's full-text rectangle-cover lemma gives `α(C) ≥ rank(A)/max_R rank(A_R)` and the
  monochromatic special case `α(C)≥rank(A)`. It is an adjacent lower-bound framework: it requires
  a supplied cover and does not derive our local port partition, shared-DAG excess bound, or guarded
  rank-tight family. Formula-size bounds do not transfer to DAG excess unaided. See
  [`certificate equivalence pass`](reviews/certificate-sharpness-equivalence-luna-followup.md).
- Golumbic–Mintz–Rotics give a constructive read-`2k` formula in `O(n^(k+1))` for normal positive
  SOP functions whose variable co-occurrence graph is a partial `k`-tree, extended to `k`-orderable
  graphs. This provides a formula witness for that structured input class, not a fan-out or excess
  bound for shared circuits. See [`read-k bounded-occurrence follow-up`](reviews/readk-bounded-occurrence-luna-followup.md).
- Metodi–Codish–Stuckey's equi-propagation derives and substitutes only equalities entailed by a
  constraint fragment; complete equi-propagation yields unit-propagation consequences and its
  monotone propagators converge to an order-independent fixpoint. Full propagation is NP-hard in
  general, and this method is not itself a topology/gate-count exclusion. A small exact-synthesis
  fragment is an actionable but unimplemented application. See [`SAT synthesis propagation pass`](reviews/sat-synthesis-pruning-luna-followup.md).
- GHKK's stable-gadget theorem bounds substitution loss for subadditive measures on composed
  unrestricted binary circuits. It limits specified generic gate-elimination frameworks; no
  closure/reduction puts the repository SAT-string `fix_many` target into its class. The theorem
  also does not transfer to free-NOT AIG cost, excess, or certificate-port parameters. See
  [`explicit elimination scope audit`](reviews/explicit-lower-bound-elimination-luna-followup.md).
- Distinction-deficit comparisons now keep three quantities apart: complete-table gate excess,
  provider-frontier residual cofactor diversity, and affine certificate-space deficit. Total gate
  threshold admits an elementary enumeration FPT bound, while substituting `k=m−1+e` does not give
  a fixed exponent in truth-table length. OBDD width requires an order; supplied-circuit treewidth
  compilation and global subfunction counts do not imply unknown-topology excess-FPT. The local
  subset-loop exponent/completeness audit remains open. See
  [`distinction-deficit literature follow-up`](reviews/distinction-deficit-literature-luna-followup.md).
- A November 2026 Academia-hosted manuscript attributed to J. A. Wittcop claims a `(2−o(1))N`
  deterministic full-`B₂` lower bound for `MCSP[n−1]` on `N=2^n` table bits. Full text was reviewed;
  author/uploader provenance, publication, attached Lean source, and proof replay remain unverified.
  Chen–Li–Yang's CCC 2022 paper states that an unconditional `2n−o(n)` MCSP circuit lower bound
  remained open, but the parameter in that sentence has not been reconciled here with the upload's
  `N=2^n` convention. Treat it as historical context, not a verified same-scale comparison. The upload
  remains a high-priority potential advance, not an established frontier update. It
  does not transfer to local excess-FPT or PEqualNP without a size-controlled reduction. See
  [`Wittcop source audit`](reviews/wittcop-mcsp-manuscript-source-audit.md) and
  [`MCSP consolidation`](papers/mcsp-variants-and-hardness.md).
- PEqualNP transfer reviews distinguish ordinary decision reductions from circuit-size reductions:
  a map `f=g∘R` yields `C(g)≥C(f)−C(R)`. Local marker encoding pays an explicit linear `R` cost;
  the published random-oracle SAT-to-MCSP result is a different decision-reduction model and gives
  no gate overhead for the fixed marker-string function. See
  [`SAT-string reduction audit`](reviews/sat-language-lower-bound-equivalence-luna-followup.md).
- Sokolov's MonBit game-DAG exactly characterizes monotone circuit size; GGKS 2020 and de
  Rezende–Vinyals 2025 add lifting lower bounds for rectangle/triangle DAGs on composed search
  relations. These are circuit-size/protocol lower-bound frameworks, not a source of the local
  certificate-projection port partition or rank-to-excess aggregation. See
  [`rectangle-DAG follow-up`](reviews/monotone-rectangle-dag-luna-followup.md).

## Retrieval and progress protocol

Use [`TOPIC_INDEX.md`](TOPIC_INDEX.md) for entry points and `python knowledge/search.py <terms...>`
for deterministic local retrieval. Source PDFs are linked, not copied. Search queries, review
levels and reference trails are stored in individual notes; do not repeat settled searches without
a stated new question. On resume, inspect this frontier and `research_queue.json`, take the first
pending dependency-free topic, and update its status and evidence paths before switching topics.

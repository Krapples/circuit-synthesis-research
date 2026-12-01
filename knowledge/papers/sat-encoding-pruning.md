# SAT encodings, symmetry, pruning, and proof complexity

*Research batch · 2026-12-01. Scope: user topics 21, 23–25. This note complements the existing SAT proof-formalization and CDCL note (../topics/sat-proof-formalization.md) and foundations review (foundations.md); it avoids repeating the full LRAT/Haaswijk summaries.*

## Model boundary: four different claims

SAT-based exact synthesis and SAT-based circuit lower bounds use the same solver machinery but prove different things.

1. A SAT encoding for size at most or exactly k is **faithful** if its satisfying assignments correspond, with a stated extraction map, to circuits in the intended basis/model and realizing the complete or partial specification. To prove an optimum, one needs a witness at k and an UNSAT proof at every smaller k (or a monotone threshold encoding plus a justified binary search).
2. A **symmetry breaker** preserves at least one assignment in every orbit of true formula symmetries. Completeness additionally leaves at most one. Adding a constraint not invariant under the specification can erase every valid circuit.
3. **Pruning/propagation** can preserve models, preserve only satisfiability, or merely guide search. These are distinct guarantees; extraction and reconstruction may be needed.
4. A checked UNSAT proof establishes that one exact CNF has no model. It does not by itself establish encoding faithfulness, and it is not a lower bound on arbitrary circuits unless every model of the circuit class is covered by that CNF family. SAT proof length is a proof-complexity measure of a propositional encoding, not circuit size.

## Explicit circuit lower bounds connected to SAT encodings

Yianni and Allahyar, [“A (17/7−o(1))n Circuit Lower Bound for Binary-Encoded 3-SAT”](https://arxiv.org/html/2611.30887v1) (arXiv:2611.30887v1, 2026-11-23), prove a circuit-size theorem for one precisely specified total Boolean function, not a runtime or resolution lower bound for a SAT solver. For w≥5, set m=2^w−1 and encode exactly m ordered 3-literal clauses over m variables using n=3m(w+1) bits. Each literal stores a w-bit identifier and sign; identifier zero is rejected, while repeated literals/clauses, tautologies, and unused variables are allowed. The function is zero on invalid identifiers and otherwise decides satisfiability. Theorem 1.1 gives B2 size at least (17/7)n−O(n log log n/log n), with a second restriction giving (17/7)n−O(n/√log n) (paper §1). B2 gates are arbitrary Boolean functions of at most two inputs, including unary/constant gates in size; depth and sharing are unrestricted (Definition 2.2, §2). The proof uses identifier-embedded robust Boolean tests, weighted gate elimination, and full algebraic degree; paper §8 reports Lean proofs of the finite inequality and asymptotic bounds and standard axioms. This is an external, recent explicit lower bound for a *different exact encoding family* from PEqualNP's self-delimiting CNF-string language. Transferring it requires an encoding-preserving reduction with control of description length and circuit overhead; no such transfer is established here. It strengthens external explicit B2 lower-bound context, but it is not a theorem about CDCL hardness.

## Exact synthesis encodings and proof obligations

The existing repository review of Haaswijk–Soeken–Mishchenko–De Micheli covers SSV, MSV, and DITT encodings, Boolean-chain model, topology families, optional symmetry breaks, and benchmark results. The mathematical conclusion to carry forward is methodological: encoding and symmetry choices changed runtime substantially on their tested four-input/two-input-operator workloads, with no monotonic rule that “more constraints” or “more symmetry breaking” is faster. These are empirical results, not asymptotic guarantees.

For a complete truth table, a direct encoding typically assigns each gate's predecessors/operator and propagates its truth-table values; it constrains the output on every input. A witness decoded from SAT is a constructive upper bound. To claim minimum size, UNSAT at lower k is needed, together with a completeness theorem for the encoding at each k.

Counterexample-guided refinement (CEGAR) can avoid initially materializing all specification points. Start with a relaxed CNF containing constraints for a subset of assignments. If SAT yields a candidate circuit, evaluate it against the full specification. A counterexample is added and the candidate is rejected; if it passes all points, it is a valid witness. An UNSAT relaxed CNF is already sound evidence of no circuit at that size because every full-spec circuit would satisfy the relaxed constraints. The loop terminates on finite total truth tables if each counterexample is new. For partial functions, only specified points constrain correctness; treating don't-care rows as fixed values can remove valid circuits and invalidate optimality.

Topology partitioning is an exact proof strategy only when the union of searched topology families covers every circuit in the target model at that size. A family used solely as a constructive search heuristic gives upper bounds, not lower bounds. If topologies are disjoint and complete, independent UNSAT certificates can combine; the combination needs a checked statement that each target circuit has a representative in one enumerated family. Preserve gate basis, fan-in, constants, output count, free/counting of NOT, depth, DAG sharing, and whether circuit inputs may be unused.

## Symmetry breaking: orbit preservation before runtime

Crawford–Ginsberg–Luks–Roy ([KR 1996](https://www.cs.uoregon.edu/Reports/TR-1996-012.pdf)) define symmetry breakers for a group acting on assignments. A symmetry of the *synthesis CNF* must preserve satisfaction of that CNF; for synthesis this includes the specification relation and cost/topology constraints. Their Proposition 3.1 says conjoining lex-order constraints V≤V^θ for every automorphism θ leaves only the lexicographically least assignment in each orbit (report pp. 4–5). Full lex-leader constraints can be enormous; partial predicates can still be sound when they preserve at least one orbit representative, even if not complete (pp. 2–3). Detection and construction can themselves be difficult.

A subtle condition for auxiliary variables is existential projection: a symmetry-breaking formula over primary and auxiliary variables is sound for the original problem only if every original orbit retains at least one satisfying extension. A lex-leader relation over auxiliaries is not sufficient unless the intended group action and extension property are proved.

Devriendt–Bogaerts–Bruynooghe–Denecker, [“Improved Static Symmetry Breaking for SAT”](https://doi.org/10.1007/978-3-319-40970-2_8) (SAT 2016), Theorem 1 gives a compact CNF encoding of a lex-leader relation for a single permutation. Their Theorem 2 proves completeness for row-interchangeability using adjacent row swaps only when the variable order matches the row matrix; the authors explicitly note that the claim fails without that order (pp. 4–6). Their preprocessor experiments are empirical: BreakID improved on most tested 2014 SAT competition benchmarks, not on every SAT instance. Partial constraints from only a generating set are sound, but need not be complete for the generated group; compositions can leave equivalent solutions.

Anders–Brenner–Rattan ([CP 2024](https://doi.org/10.4230/LIPIcs.CP.2024.3)) establish a complexity boundary. Their Theorem 1 says that a polynomial-time algorithm generating complete SBPs for row-column symmetry would imply GI∈coNP; Theorem 2 gives the same implication for fixed-t Johnson actions (pp. 3:3–3:5). These hardness implications still hold for circuit SBPs with polynomially many auxiliary variables (Theorems 13/15, §3.3). In the other direction, Theorem 3 yields quasi-polynomial-size complete circuit SBPs for any permutation group via string canonization, and Theorem 4 gives linear-size SBPs for automorphism groups of trees (p. 3:5). Do not turn a conditional implication to GI∈coNP into unconditional intractability. In synthesis, only use a proved subgroup of symmetries if a complete group is too costly; correct partial symmetry reduction may help, but no general solver-speed theorem follows.

**Circuit-specific safety checklist.** Safe common transformations include permuting gate indices only where a valid topological renaming exists; swapping commutative operands with the operator truth table transformed consistently; and permuting equivalent primary inputs only if the specification is invariant under that permutation. Input relabeling, output phase, NPN normalization, gate-type relabeling, and identical-gate ordering are not automatically symmetries of a fixed target. Verify each action maps all satisfying models to satisfying models and is invertible on the orbit. For lower-bound CNFs, a symmetry breaker may safely remove redundant circuit encodings only after proving that every semantic circuit has at least one surviving encoding.

## Sound pruning and propagation

Use an explicit guarantee label for every reduction:

| Reduction or step | Mathematical guarantee | Additional obligation |
|---|---|---|
| Unit propagation on CNF | Sound forced literals; conflict certifies current partial assignment impossible; propagation preserves all models consistent with the forced literals | Correct clause semantics and assignment trail |
| Add a clause logically implied by the current CNF (e.g. checked learned clause) | Model-preserving strengthening | Verify entailment / proof trace |
| Delete a subsumed clause or apply a SAT-preserving preprocessing rule | Usually equisatisfiability, not necessarily identical model set | Reconstruct witness or preserve projection needed for synthesis |
| Symmetry-breaking predicate | At least one model/orbit survives if sound; exactly one if complete | Prove actual group action and extension property |
| Admissible lower bound in branch-and-bound | Prunes branch only if bound exceeds incumbent/target | Prove bound for every completion in exact target model |
| Empirical heuristic, score, or incomplete topology family | No completeness guarantee | Can find candidate upper bounds; cannot justify UNSAT/lower bound |

For exact synthesis, an admissible size lower bound must account for remaining essential behavior and the actual gate-cost convention. Examples of safe ingredients, when proved for the right model, include support/dependence bounds, algebraic degree for nonlinear gates, exact restrictions with known gate deletion, module lower bounds, and circuit topology constraints that are logically implied by every realization. A heuristic score may order branches but cannot exclude them in a complete lower-bound search.

Propagation strength and semantic soundness are separate. A redundant clause may improve unit propagation; a sound pruning rule need not be propagation-complete. Conversely, a stronger-looking constraint can be unsound if derived under an unstated basis, phase, topology, or partial-specification assumption. Keep an independently checkable derivation for every pruning clause that can make the final instance UNSAT.

### Propagation-complete cardinality encodings do not certify synthesis pruning

The [propagation second pass](../reviews/synthesis-propagation-second-pass.md) records a sharp recent cardinality-encoding boundary. For AtMostOne on (n) inputs, Krapivin–Przybocki–Subercaseaux, SAT 2026 Theorem 2, prove every existential CNF encoding (even without propagation completeness) needs at least (2n+\sqrt{n+1}-2) clauses for (n\ge8); their Theorem 1 constructs a propagation-complete encoding with (2n+2\sqrt{2n}+O(n^{1/3})) clauses. The earlier Kučera–Savický–Vorel Theorem 2.8 gives the PC-specific (2n+\sqrt n-2) lower bound and the stronger (2n+2\sqrt n-3) bound for 2-CNF, retaining a special-model result. An input-relative PC encoding guarantees unit propagation derives all input literals logically forced by the encoded constraint under those input assumptions; it does not make unit propagation complete for an enclosing arbitrary synthesis CNF.

In exact synthesis, changing an AMO/EO selector encoding is safe only if its existential projection represents the same selector assignments. Clause-count lower bounds constrain that subconstraint's encoding, not the enclosing circuit CNF. PC can expose forced selector choices earlier, but does not prove that any gate/topology branch may be deleted; every pruning clause still needs a model-preservation or admissible-bound proof. The 2026 appendix experiments are preliminary and instance-family-specific, not a theorem that PC is faster or slower.

## CDCL, resolution, and what an UNSAT proof means

Atserias–Fichte–Thurley, [“Clause-Learning Algorithms with Many Restarts and Bounded-Width Resolution”](https://doi.org/10.1613/JAIR.3152), JAIR 40 (2011), 353–373, DOI 10.1613/JAIR.3152; SAT’09 preliminary version. They analyze a randomized restart-based DPLL algorithm with unit propagation and a clause-learning scheme. Theorem 13 gives probability at least 1/2 of learning the empty clause within 4m ln(4m)n^k conflicts/restarts when the CNF has an n-variable, width-k, length-m resolution refutation; Corollary 18 yields O(k(k+1) log(kn)n^(2k+1)) under the bound m≤4n^k (§§3–4, journal pp. 369–370). The result concerns an idealized algorithm and bounded-width resolution; it is not a guarantee about every practical CDCL configuration or a theorem that CDCL efficiently decides arbitrary SAT.

Resolution proof complexity gives lower bounds on refutations of particular CNFs. For example, exponential resolution-size lower bounds imply that a CDCL trace restricted to resolution-like learned clauses cannot be short on that CNF. The converse simulation results depend on solver features such as restarts, asserting learning schemes, and clause retention. DRAT/LRAT extend the checkable proof languages beyond plain resolution, so a resolution lower bound should not be claimed to constrain arbitrary RAT proofs without an appropriate simulation theorem.

A verified DRAT/LRAT/GRAT trace establishes UNSAT of the exact parsed CNF under the checker theorem. End-to-end circuit exclusion still requires: (i) a pinned input specification; (ii) proof that the encoding is complete for all target circuits at the queried budget; (iii) proof that any preprocessing/symmetry constraints preserve the target's models or at least one representative; (iv) a checked certificate for each UNSAT CNF; and (v) witness extraction/semantic evaluation for SAT cases. Proof logging strengthens confidence in the SAT verdict, not in an unproved modeling bridge.

## Comparison with repository research and actionable priorities

Existing local research (sat-search/NOTES_SAT_ENCODING_BOUNDS.md, experiments/sat_encoding_bound_review.py, knowledge/topics/sat-proof-formalization.md) includes PEqualNP-specific string-encoding restrictions, selected checked free-NOT and counted-gate transformations, SAT proof-certificate infrastructure reviews, and the Haaswijk exact-synthesis review. These are not interchangeable with the external binary-encoded 3-SAT family above. The repo's exact circuit synthesis experiments also contain many mathematical filters and finite verification artifacts; classify each as theorem-proved, exhaustive on a bounded universe, solver-checked, or heuristic before using it to exclude branches.

| Opportunity | Next check |
|---|---|
| Encoding coverage | Write a model-to-CNF semantic theorem for each encoding and budget; include unary/constants, unused inputs, output convention, basis, and sharing. |
| Symmetry audit | Express each candidate symmetry as a group action on the full encoded model; test specification invariance, cost invariance, topological constraints, and auxiliary-variable extension. |
| CEGAR | Prove relaxed constraints are a superset of full-spec circuits; require fresh counterexamples and validate final candidates against all specified rows. |
| Sound mathematical pruning | Attach each pruning clause to an admissible lower-bound or equivalence lemma with exact model parameters; keep heuristics ordering-only. |
| Certificate chain | Store CNF, preprocessing map, proof, checker version, and semantic bridge; independently check both CNF-to-spec and proof-to-UNSAT steps. |
| Proof-complexity targeting | If CDCL dominates, formulate a resolution/RAT proof-size question about the generated CNF separately from semantic circuit complexity. Try width/treewidth and known resolution-hard formulas only after verifying encoding preserves the relevant structure. |
| Transfer from explicit SAT lower bounds | Compare input language, exact field encoding, length, promise/invalid-string behavior, and basis; prove a reduction with linear distortion before importing a coefficient. |

### Review status and unresolved coverage

Full-text primary review: Yianni–Allahyar arXiv v1 sections 1–8; Crawford et al. KR report core definitions and lex-leader proposition; Devriendt et al. SAT 2016 Theorems 1–2 and experiments; Anders et al. CP 2024 main theorems and symmetry definitions; Atserias et al. JAIR 2011 main theorem/corollary and proof-complexity framing. Existing Haaswijk and LRAT work is cross-referenced rather than duplicated. The raw source register records all metadata and classification boundaries.

Open: no fresh independent Lean build/replay of the Yianni–Allahyar Zenodo artifact in this task; no exhaustive audit of every optional symmetry clause in current local encoders; and no proof-size classification of the repository's SAT benchmark CNFs. No claim that local pruning is universally complete is made.

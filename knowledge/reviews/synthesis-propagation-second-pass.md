# Propagation-complete encodings: pruning strength and exact-synthesis limits

**Review date:** 2026-12-01. **Scope:** what unit propagation can guarantee for encoded finite constraints, and how to keep that guarantee separate from pruning a circuit family. Full mathematical text was reviewed for the two primary sources below. This is not a clause-by-clause audit of SynSat's CNF or a runtime reproduction.

## Definition: propagation completeness is a local inference guarantee

Let a constraint f on inputs X be encoded by a CNF φ(X,Y), where auxiliary variables Y are existentially projected: for every total assignment τ to X, f(τ) is true iff φ restricted by τ is satisfiable. The input-relative propagation-complete (PC) property says: whenever a partial assignment to literals of (X), together with (f), entails another input literal ℓ, unit propagation on φ under the same assumptions derives ℓ or detects conflict. Some literature uses a stronger “formula PC” definition that also requires propagation over auxiliary literals; state the convention.

For AtMostOne(x₁,…,xₙ), PC means xᵢ=1 propagates every xⱼ=0 for j ≠ i, and assigning two inputs true produces a unit-propagation conflict. For ExactlyOne it also means that if all but one input are false, the remaining input is propagated true. PC describes propagation on the constraint's input variables; it does not mean unit propagation decides arbitrary CNFs containing that constraint.

## Established size tradeoffs for AtMostOne

### Kučera–Savický–Vorel (TCS 2019)

Petr Kučera, Petr Savický, and Vojtěch Vorel, “A Lower Bound on CNF Encodings of the At-Most-One Constraint,” *Theoretical Computer Science* 762 (2019), 51–73, DOI [10.1016/j.tcs.2018.09.003](https://doi.org/10.1016/j.tcs.2018.09.003). Full arXiv v3 dated 2018-07-12; Theoretical Computer Science publication 2019. Full mathematical sections reviewed: §§2.2–2.5, 3.1–3.4, 4–6; focus Theorem 2.8 and its P-encoding reductions/proofs in §§4–6.

Theorem 2.8: every PC CNF encoding, with any number of auxiliary variables, of AtMostOne or ExactlyOne on n inputs has at least 2n + √n − 2 clauses for n ≥ 9; in 2-CNF the lower bound improves to 2n + 2√n − 3. For 3 ≤ n ≤ 8, their minimum is 3n − 6. The proof reduces PC to two necessary P-encoding properties: each xᵢ remains satisfiable when set true, and x_i unit-propagates not x_j for every distinct j. It uses a normalization to regular form or an inductive reduction removing at least three clauses while reducing the number of input variables by one. This is a lower bound on clauses of the *constraint encoding*, not on circuit gates, synthesis CNFs generally, or proof length.

Their context: a sequential/ladder PC encoding uses 3n − 6 clauses and n − 3 auxiliaries; Chen's product encoding is 2n + 4√n + O(n^(1/4)) clauses and O(√n) auxiliaries. No universal claim that more propagation-complete encodings are faster follows from these size bounds.

### Krapivin–Przybocki–Subercaseaux (SAT 2026)

Andrew Krapivin, Benjamin Przybocki, and Bernardo Subercaseaux, “Near-Optimal Encodings of Cardinality Constraints,” SAT 2026, LIPIcs 377, Article 23, pp. 23:1–23:17, DOI [10.4230/LIPIcs.SAT.2026.23](https://doi.org/10.4230/LIPIcs.SAT.2026.23); full version arXiv:2603.28954v2 (2026-04-16; v1 submitted 2026-03-30). Full SAT proceedings text and full arXiv v2 proof appendices/empirical section reviewed; see Definitions 1–2, Theorems 1–4, Corollary 1, Appendix G. The authors acknowledge that Petr Savický found an error in an earlier version; this record relies on v2 and the published proceedings text.

- **Theorem 1 (multipartite encoding):** PC AtMostOne encoding with 2n + 2√(2n) + O(n^(1/3)) clauses and √(2n) + O(n^(1/3)) auxiliary variables. The construction interprets Chen's product encoding graphically and uses a complete multipartite graph, together with an embedded AtMostTwo constraint.
- **Theorem 2 (unrestricted encoding lower bound):** *every* CNF encoding of AtMostOne, including non-PC encodings with auxiliaries, needs at least 2n + √(n+1) − 2 clauses for n ≥ 8. Combined with Theorem 1, minimum clause count is 2n + Θ(√n). This strengthens the earlier PC-only lower bound in generality, with a slightly shifted bound.
- **Theorems 3–4 (general AtMost-k):** grid-compression encodings have 4n + o(n) clauses for k=o(n); disjunctive-grid compression gives 2n + o(n) for k=o(n^(1/3)). These encodings and Sinz's encoding are not propagation complete. The constructions rely on hash-family/grid compression and disjunctive switching, and are encodings in the existential-projection sense.
- Appendix G experiments are preliminary and family-specific: non-PC encodings perform poorly on one pigeonhole-like UNSAT family, well on an easier large family, and mixed on a layered family. The paper explicitly cautions that performance depends on solver, remaining constraints, and instance family. This is evidence against treating PC as a universal runtime guarantee, not a theorem that PC is unnecessary in all workloads.

## Application to exact synthesis and sound pruning

The local SAT reviews already distinguish selector semantics, topology coverage, symmetry-orbit preservation, and target-derived lower-bound pruning. PC adds a *propagation-strength axis*:

1. First prove the projected CNF represents exactly the legal assignments/circuits for the constraint. Changing from pairwise to sequential, product, or multipartite AMO encoding is safe only if the existential projection over the one-hot input selectors is the same.
2. Separately ask whether unit propagation finds every literal forced on those selector inputs. A PC encoding can expose conflicts and forced choices earlier; that changes solver deductions, not the set of semantic circuits.
3. A pruning clause used in a lower-bound CNF must be logically implied by the full synthesis model (or preserve at least one same-cost representative for every semantic circuit, in the case of a symmetry break). Merely strengthening propagation or observing a solver conflict on a restricted topology does not prove unrestricted circuit nonexistence.
4. Keep the clause lower bounds scoped to their named cardinality functions. If an exact synthesis encoding contains an AMO/EO subconstraint, they bound only the clauses needed to encode that subconstraint under the paper's input-variable projection; they do not lower-bound the enclosing synthesis CNF unless a reduction forces that precise subencoding and cost measure.

For SynSat, these results are most actionable for any exactly-one gate/operator/fanin selectors that are bottlenecking unit propagation. Compare a compact encoding and a propagation-complete encoding on the same projected model, then measure runtime separately; do not infer sound pruning from runtime or PC status. The repository's proof-mode clause filters still need their own target-basis, phase, and topology proof obligations.

**Classification:** PC and clause-bound theorems are established source-reviewed results in the precise cardinality-encoding model. The 2026 AtMostOne lower bound subsumes the 2019 lower bound in scope, though the 2019 result retains its sharper special 2-CNF statement and is the source for the PC proof framework. No result reviewed here subsumes or contradicts SynSat's target-derived gate elimination, exact-synthesis topology coverage, or certificate pruning. Local CNF projection and proof-mode soundness remain open implementation-specific audits.

## Search and review status

Queries: “propagation-complete CNF encoding lower bound at-most-one,” “unit propagation exact synthesis gate selector encoding,” “AtMostOne unrestricted CNF encoding lower bound 2026,” and cited-work search for exact-one, sequential, product, and grid-compression encodings. Google Scholar was available only as a citation link from arXiv; theorem review used open primary arXiv and LIPIcs full texts. No separately billed API used. No local CNF was benchmarked and no SynSat code was changed.

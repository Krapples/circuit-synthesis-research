# Second-pass audit: certified SAT pruning and circuit-synthesis transfer

**Review date:** 2026-12-01. **Scope:** proof-producing symmetry pruning and its possible use in exact circuit-synthesis encodings, with a targeted check of the existing pruning review. Full published text was reviewed for Anders–Codel–Heule (SAT 2026), including Theorem 4, Lemma 5, the orbitopal-fixing rule, algorithm and experiments. The SAT 2023 symmetry-interface paper was checked at its publisher full text for Theorem 4 and the framework; eSLIM's full paper and the synthesis-pruning review were used for comparison. This is not an exhaustive CDCL or preprocessing survey.

## New close result: short certified symmetry clauses

Markus Anders, Cayden Codel, and Marijn J. H. Heule, “Simplify, Order, Break, Repeat,” SAT 2026, LIPIcs 377, Article 4, DOI [10.4230/LIPIcs.SAT.2026.4](https://doi.org/10.4230/LIPIcs.SAT.2026.4). The publisher gives the full open text at [Dagstuhl](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/html/LIPIcs.SAT.2026.4/LIPIcs.SAT.2026.4.html); publication metadata appears in its front matter. Relevant full-text locations: §2.3 (orbitopal fixing), §3, Theorem 4 and Lemma 5 (iterated Schreier–Sims cuts), §4 (algorithm and invariants), §§5.1–5.3 (benchmarks and proof checking).

For a CNF $F$ and a subgroup $\Gamma\leq\operatorname{Aut}(F)$ of *syntactic* literal-permutation symmetries, define at a literal $\ell$ the Schreier–Sims table cuts
$$\operatorname{SST}_{\Gamma}(\ell)=\{(\neg\ell\vee\ell'):\ell'\in O_{\Gamma}(\ell),\ \ell'\ne\ell\}.$$
Theorem 4 states both (i) $F$ and $F\wedge\operatorname{SST}_{\Gamma}(\ell)$ are equisatisfiable and (ii) there is a substitution-redundancy (sr) proof deriving the added clauses, using one sr step per added clause. The proof repairs a satisfying assignment that violates a cut by applying a symmetry that maps $\ell$ to the falsified orbit member. Lemma 5 shows that the pointwise stabilizer $\Gamma_{(\ell)}$ remains a symmetry group after adding the cuts, enabling a stabilizer-chain iteration. Theorem 4's guarantee is equisatisfiability and symmetry-preserving solution reduction, not preservation of every assignment/model.

The same paper's orbitopal fixing (§2.3) applies only when the formula contains a matrix of literals with row-interchangeability and each column is a unique-literal clause. It then adds a prescribed triangular set of unit clauses. The key lemma is that a satisfiable unique-literal clause can be satisfied by exactly one of its literals; row permutations move that true literal to the selected region. This is a structural special case, not an arbitrary cardinality or one-hot encoding rule.

The algorithm repeats CNF simplification, symmetry detection, and unit/binary symmetry breaking. Iteration can expose further symmetries; formula simplifications must maintain equisatisfiability, and every new symmetry subgroup must remain a subgroup of the simplified formula's automorphism group. The paper reports proof-checked sr/DRAT runs and benchmark gains (SAT Competition 2025 PAR-2 improved 22%, SAT anniversary track 12%; §5). Those are workload measurements, not a theorem of solver speedup. Their own experiments show nonuniform effects across benchmark families, and practical iteration/clique/group-computation limits are used (§§4–5).

### Exact-synthesis transfer condition

This result supplies a practical *proof-producing symmetry layer* for exact-synthesis CNFs when the following bridge is proved for the actual encoding:

1. The permutations are automorphisms of the complete encoded CNF (including target rows, gate operators, output selectors, padding, and auxiliary variables), not merely symmetries of the abstract circuit graph.
2. The extracted circuits from assignments in an orbit have the same required function and gate cost, with a reconstruction map from a surviving representative to a legal circuit.
3. For minimum-size claims, the encoding/topology family is already complete for the intended model at each bound; symmetry reduction cannot repair missing topologies.
4. The symmetry proof is composed with the SAT solver proof for the *augmented* CNF, and the exact proof-system/checker supports the sr additions.

Theorem 4 is especially attractive because it gives linear-many short sr justifications for its clauses, avoiding full lex-leader formula blowup. It does not automatically provide a symmetry group, identify the useful orbit order, preserve a particular witness, or apply to the local semantic pruning rules in SynSat. It could reduce duplicate *encodings* only after those maps and conditions are supplied.

## Connections to existing results

- Crawford–Ginsberg–Luks–Roy and Devriendt et al. supply static lex-leader/row-interchangeability foundations already summarized in [`papers/sat-encoding-pruning.md`](../papers/sat-encoding-pruning.md). The 2026 result adds repeated simplification and compact sr-certified unit/binary orbit cuts. It does not replace the orbit-survival obligation for target-specific circuit CNFs.
- Anders–Schweitzer–Soos, “Algorithms Transcending the SAT-Symmetry Interface,” SAT 2023, LIPIcs 271, Article 1, DOI [10.4230/LIPIcs.SAT.2023.1](https://doi.org/10.4230/LIPIcs.SAT.2023.1), §§3–6 and Theorem 4, gives an instance-linear algorithm for finest disjoint direct decomposition of a supplied joint graph/group pair and instance-quasi-linear algorithms/heuristics for related orbit and group-structure tasks. This improves symmetry *analysis* interfaces, but its input still includes the symmetry/group information and it is not a circuit-specific pruning theorem. The 2026 algorithm builds on this family of structural tools.
- eSLIM (Reichl–Slivovsky–Szeider, SAT 2024) uses a different semantic invariant: a replacement circuit implementing the Boolean relation of allowed local input/output pairs preserves the enclosing circuit's function. Its guarantee is contextual local replacement; a global truth-table synthesis problem has no outer context from which to derive those don't-cares. The source and exact limit are already detailed in [`reviews/synthesis-pruning-propagation-prior-art.md`](synthesis-pruning-propagation-prior-art.md).
- Haaswijk et al.'s chain normalizations and topology-family encodings remain model-specific. “More constraints” is sound only if the relevant normalization has a same-cost representative in the chain model and each topology family used for lower bounds covers all circuits. Neither the new SAT symmetry result nor a checked sr proof establishes such coverage.

## Action for SynSat and PEqualNP

The directly reusable idea is a staged symmetry preprocessor that alternates safe CNF simplification with small proof-certified orbit cuts, then passes the augmented CNF and proof trace to a standard UNSAT certificate path. First investigate syntactic automorphisms induced by gate renaming, commutative input slots, and truly symmetric primary-input relabelings in each encoded target. Prove the automorphism at the CNF level; target invariance can fail even if the unlabelled gate DAG has the symmetry. Keep the resulting gain classified as an encoding search reduction, not a lower bound on semantic circuits, unless topology completeness and extraction have been separately established.

This paper does **not** validate or invalidate SynSat's current target-derived pruning, its no-reapplication rewrite, or PEqualNP's gate-elimination inequalities. Those are semantic circuit claims requiring their own basis/phase/cost proofs. It offers a certified way to remove symmetric propositional assignments and a testable future implementation direction.

## Search and review boundary

Search terms included “proof-producing symmetry breaking SAT,” “substitution redundancy symmetry clauses,” “Schreier–Sims table cuts,” “iterated symmetry breaking SAT simplification,” and “exact circuit synthesis symmetry proof.” The 2026 primary publisher HTML was reviewed at the sections listed above. The 2023 SAT paper publisher PDF/full text was reviewed for its computational setting and Theorem 4. eSLIM and the existing repository note were cross-checked, not rewritten. No SynSat code, proof checker, or SAT run was changed or executed. No universal runtime, circuit-size lower bound, or semantic-circuit novelty claim is made.

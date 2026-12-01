# SAT instance compression is a different lower-bound object

**Review date:** 2026-12-01. **Scope:** a focused extension of [`explicit-sat-lower-bounds-and-encoding.md`](explicit-sat-lower-bounds-and-encoding.md): determine whether kernelization lower bounds for SAT/CSP instances constrain synthesis-CNF clause counts, serialized SAT-language circuits, or proof size. Full mathematical text was read for the source below; existing full reviews of parity CNF encodings, AtMostOne encodings, idealized BVA, and the binary-encoded 3-SAT circuit bound were checked to prevent duplicate claims.

## Source result: Exact-SAT sparsification and bit-size lower bound

Bart M. P. Jansen and Astrid Pieterse, “Optimal Sparsification for Some Binary CSPs Using Low-Degree Polynomials,” first presented as an extended abstract at MFCS 2016, LIPIcs 58, Article 71, pp. 71:1–71:14, DOI [10.4230/LIPIcs.MFCS.2016.71](https://doi.org/10.4230/LIPIcs.MFCS.2016.71). The expanded version is arXiv:1606.03233v3 (2019-06-28) and *ACM Transactions on Computation Theory* 11(4), Article 28:1–28:26 (2019), DOI [10.1145/3349618](https://doi.org/10.1145/3349618). **Full text reviewed:** arXiv §§1–2, §§3.1 and 4.1; Theorem 5, Theorem 3.22 and Corollary 3.23; the expanded author thesis version’s pp. 36–37, 51–54 gives the same construction and proof chain. Publication history cross-checked against Dagstuhl and TU/e bibliographic records.

### Exact statement and assumptions

Exact SAT asks whether a Boolean assignment makes **exactly one literal true in every clause**. For unbounded clause length, parameterize by the number (n) of variables. Corollary 3.23 in the expanded text states: **unless (mathrm{NP}\subseteq\mathrm{coNP/poly}), Exact SAT has no generalized kernel of size (O(n^{2-\varepsilon})), for any (\varepsilon>0).** A generalized kernel may output an equivalent instance of another parameterized problem; the bound is on the total output encoding and output parameter, not simply its clause count.

The paper also gives a matching quadratic-bit upper bound in this unbounded-width setting. Encode each clause as a linear equation over (\mathbb Q):

$$\sum_{x_i\text{ positive in }C}x_i+\sum_{\neg x_j\text{ in }C}(1-x_j)=1.$$

The assignment satisfies (C) in the exact-one sense exactly when it satisfies that equation. A row basis of the augmented coefficient matrix ((A\mid b)), which has at most (n+1) columns, leaves at most (n+1) equations and preserves the full Boolean solution set: every removed equation is a linear combination of retained ones. An unbounded-width clause takes (O(n)) bits to encode, so this produces (O(n^2)) bits. The paper shows the exponent cannot be lowered by polynomial-time preprocessing under its assumption, even when the output may be a generalized-kernel instance.

### Proof route and boundary

For the lower bound, the expanded text proves a degree-2 cross-composition from Red-Blue Dominating Set to Exact Red-Blue Dominating Set (Theorem 3.22, thesis pp. 51–54), then uses a linear-parameter transformation from Exact Red-Blue Dominating Set to Exact SAT. Cross-composition kernel lower bounds yield the “unless NP is contained in coNP/poly” conclusion. This is a conditional instance-compression barrier; it is not a lower bound on deterministic Boolean circuit size, CNF encoding complexity of a fixed function, or resolution/DRAT proof length.

The rank/basis pruning is useful constructive sparsification for the exact-one constraint language. Its parameter is the number of variables and its cost is encoded bits. For bounded clause width (d=O(1)), the retained (n+1) clauses each need (O(\log n)) bits, giving (O(n\log n)), so the quadratic lower bound is specifically tied to allowing unbounded-width clauses. Clause count alone misses this representation-cost distinction.

## Comparison with exact synthesis and local SAT results

- **Against a synthesis CNF:** no implication. A bounded-circuit synthesis formula represents candidate topologies and a truth-table/specification relation. The Exact-SAT kernel theorem does not lower-bound its clauses or variables, nor show that a smaller CNF cannot encode that relation.
- **Against existential CNF function encoding:** also distinct. The 2026 (\mathrm{enc}(f)) measure allows existential auxiliary variables and asks for a CNF whose projection computes one fixed Boolean function. Exact-SAT sparsification maps a whole instance, preserving its answer, to an equivalent kernel; its output may be another problem. The quantifiers, input object, and bit measure differ.
- **Against PEqualNP/SatBridge:** distinct from a circuit computing whether a serialized instance is satisfiable. A lower bound on kernel bit size does not imply a lower bound on gates for the local self-delimiting `SAT` language. Such a consequence would need a length-controlled reduction and a circuit simulation argument.
- **Against proof complexity:** no transfer to refutation length. A kernel bound constrains polynomial-time preprocessing, while proof length measures derivations for a fixed CNF in a proof system.
- **Adjacent exact-synthesis lower-bound work:** the reviewed Yianni–Allahyar theorem lower-bounds gates for one specified binary 3-SAT serialization in full (B_2); AtMostOne bounds CNF clauses for one relation; parity bounds clauses/width for existential encodings; BVA bounds only a transformation class or output-2-CNF reencodings. These remain incomparable measures, not contradictions.

## Actionable use

1. In every synthesis-encoding claim, report clause count, literal count, auxiliary variables, encoded bit length, circuit basis/gate count, and proof size separately.
2. If a SynSat preprocessing rule claims smaller formulas while preserving satisfiability, treat it as a reencoding/transformation result and prove its semantic invariant; Exact-SAT sparsification suggests linear-algebraic redundancy elimination only when the relation has the needed low-degree polynomial representation.
3. Do not cite this theorem to argue that synthesis CNFs need \(\Omega(n^2)\) clauses. The result only says a polynomial-time generalized kernel for unbounded-width Exact SAT cannot have (O(n^{2-\varepsilon})) total bits under “NP not subset coNP/poly.”
4. The repository’s exact synthesis correspondence remains the immediate theorem needed for a checked UNSAT-to-circuit exclusion: all legal size-≤s circuits must map to CNF models. No kernelization or encoding-size source supplies that bridge.

## Search and review record

Search terms: “exact SAT no kernel (n^{2-\epsilon}) bits,” “SAT sparsification lower bound encoding size unbounded clauses,” “CNF encoding complexity versus kernelization,” and “exact synthesis CNF clause lower bound.” Reviewed the full arXiv v3, theorem/proof sections of the expanded author thesis, Dagstuhl proceedings metadata, and the existing local comparison notes. No source was located that establishes a general lower bound on clauses in the repository’s candidate-circuit CNFs or a proof-size lower bound for those exact CNFs. This is a scoped negative search, not an exhaustive impossibility claim.

**Classification:** theorem correctness is source-reviewed, not independently reconstructed; publication is peer-reviewed MFCS 2016 plus expanded TOCT 2019; relation to local semantic-circuit or synthesis-CNF results is complementary and does not subsume them. Novelty of repository claims is unresolved by this comparison.

Source metadata and review classifications: [sidecar](synthesis-encoding-lower-bounds-second-pass.sources.jsonl).

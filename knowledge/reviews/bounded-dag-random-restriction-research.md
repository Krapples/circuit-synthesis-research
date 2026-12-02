# Random restrictions and shrinkage for shared DAG circuits

**Review date:** 2026-12-01. **Queue scope:** bounded-DAG random-restriction research question. This is a focused review of formula and comparator-circuit shrinkage as potential methods for the repository's low-excess DAG work. A search that did not locate a theorem is not evidence that none exists.

## Established results and model boundaries

### De Morgan formulas: quadratic shrinkage is tree-specific

For a De Morgan formula (a fan-in-two AND/OR/NOT tree), Håstad's published theorem states that under the product random restriction (R_p), the expected size of the restricted formula is at most
\[
O\!\left(p^2\left(\log\frac1p\right)^{3/2}L+p\sqrt L\right),
\]
for original size (L) (SIAM J. Comput. 27(1), 48–64, 1998, DOI 10.1137/S0097539794261556; publisher abstract). This is an expected *formula-size* upper bound, not a claim about minimum shared-DAG size. The theorem's formula representation duplicates shared subcomputations and has fan-out one, so replacing (L) by the gate count of a DAG is unsupported without an additional conversion or DAG-specific argument.

Filmus–Meir–Tal extend the formula result to random projections. Their full paper proves shrinkage statements for fixing and hiding projections (Theory of Computing 19, Article 7, pp. 1–51 (2023), Theorem 3.6 and related theorems in §3; DOI 10.4086/toc.2023.v019a007). The construction of the explicit hard function and the formula lower bound is also specialized: their Theorem 1 gives an explicit (h_n\in AC^0) computable by uniform depth-four unbounded-fan-in formulas of size (O(n^3)), while every De Morgan formula for (h_n) has size (n^{3-o(1)}) (ITCS 2021 extended abstract, pp. 89:1–89:7). The restrictions/projections are designed to preserve the hard function's structure. Neither theorem changes the formula-versus-DAG boundary.

### Comparator circuits: positive shrinkage in a different bounded-fan-out model

Cavalar–Lu study comparator circuits: sequential AND/OR comparators on wires, with literal-labeled initial wires and one output wire. They explicitly describe the model as bounded fan-out and distinguish its wire and gate measures from general circuits (ITCS 2022, Article 34; expanded Algorithmica 85, 2131–2155 (2023), DOI 10.1007/s00453-022-01091-y; arXiv:2111.14974). The full paper's Lemma 15 / Appendix B gives pseudorandom restrictions for a function of comparator wire complexity \(\ell=n^{\Omega(1)}\), with restriction density (p=\ell^{-2/3}), whose surviving comparator wire complexity is at most (2^{O(\sqrt{\log\ell})}p\ell) except with inverse-polynomially small probability; the distribution uses polylogarithmically many random bits and is locally computable (full paper §§6.1, Appendix B). This feeds a PRG with seed length \(\ell^{2/3+o(1)}\) and an MCSP lower bound against comparator circuits (Theorems 16–17).

The comparator theorem is a useful proof-pattern precedent: allocate each variable's wire occurrence weight, isolate heavy variables, and use limited-independence concentration on light-variable weight. It is not a theorem for arbitrary fan-out DAGs: comparator gates preserve a wire-based state and bounded-fan-out architecture, and its complexity measure is number of wires. The local low-excess parameter (e=B-m+1) bounds the *maximum* fan-out by (e+1) under the repository's trimmed connected binary multigraph convention, but it does not fix the number of repeated readers or give the comparator wire semantics. A transfer would need an explicit representation theorem and a restriction-to-DAG-size inequality with dependence on (e).

### Formula shrinkage to general circuits is not automatic

Impagliazzo–Meka–Zuckerman define a shrinkage exponent for circuit classes and derive PRGs from shrinkage proofs; their theorem-level instantiations cover De Morgan formulas, arbitrary-basis formulas, read-once formulas, and branching programs, not unrestricted shared Boolean DAGs (ECCC TR12-057, 2012, §§1–2; source-reviewed full text). Generality of the PRG reduction is conditional on having the relevant class-specific shrinkage property. A formula lower-bound restriction argument therefore cannot be cited as an arbitrary-circuit shrinkage theorem.

## Relation to local excess and actionable question

The repository defines (e=B-m+1) for connected trimmed fan-in-two DAGs, retaining parallel operand-occurrence edges and omitting the output sink. The cycle-rank identity and (\mathrm{fanout}_{max}\le e+1) are structural facts from the local DAG audit, but they do not imply that a restriction shrinks gate count by (p^{\gamma(e)}): a bounded maximum fan-out is not a bound on total duplicated formula size independent of (m), and restrictions can expose, merge, or make shared nodes redundant. Existing formula proofs count occurrences and use tree recurrences; comparator shrinkage exploits its own wire model.

**Open mathematical target:** for a stated random restriction family and an (n)-input trimmed binary DAG of size (m), excess (e), and restricted function (f|_\rho), seek a bound on the *minimum DAG size* of (f|_\rho), e.g. an expectation or high-probability inequality of the form (g(e)+p^{\gamma(e)}m), with exact dependence on (e), gate basis, free/counting NOTs, and constants. It must account for shared subgates without expanding to a formula of potentially much larger size. Potential first steps: (i) prove a bound for (e=0) that specializes to a tree/formula model under the local trimming rule; (ii) characterize how fixing a primary input changes cycle rank and fan-out excess; (iii) test whether a one-chord / (e=1) DAG admits a formula decomposition with an additive interface cost; and (iv) search for counterexamples from repeated subfunction sharing before attempting a general induction.

**Novelty status:** unresolved. This pass found established results for formulas and comparator circuits, but no source in its bounded search establishes the requested theorem for arbitrary DAGs parameterized by the repository's edge excess. Do not claim nonexistence or originality from that search alone.

## Sources and review scope

Machine-readable bibliographic and review records are in [the source sidecar](bounded-dag-random-restriction-research.sources.jsonl). Håstad's publisher abstract and bibliographic metadata were reviewed, and an author-hosted full-text PDF was accessible but only the abstract/result was extracted in this pass; mark it abstract-level mathematical review. Filmus–Meir–Tal's 2023 full paper theorem sections and ITCS metadata were reviewed. Cavalar–Lu's full arXiv text and published Algorithmica metadata were reviewed, including its comparator definition and shrinkage/PRG sections. No Lean proof, code, or local theorem was checked.

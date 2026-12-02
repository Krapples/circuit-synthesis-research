# Ilango SAT-to-MCSP: full-text review

**Luna literature follow-up, 2026-12-01.** This replaces the earlier abstract-only review for the principal theorem by inspecting ECCC TR23-165 Revision 1 in full (50 PDF pages), especially §1.2.1, §2.2, the reduction in §4, and the completeness and soundness analyses in §§6–7. The FOCS proceedings record and author-linked copy were also checked. This is a source review, not an independent reconstruction of the proof.

## Bibliographic record and revisions

Rahul Ilango, “SAT Reduces to the Minimum Circuit Size Problem with a Random Oracle.” First posted as ECCC TR23-165 on 2023-11-05; FOCS 2023, IEEE 64th Symposium on Foundations of Computer Science, pp. 733–742; ECCC Revision 1 posted 2025-03-05. Revision 1 explicitly says it “Fixed bug regarding multi-output Lupanov in Section 6.2.” The paper was subsequently published in *SIAM Journal on Computing* 55(3) (2026), DOI [10.1137/24M1652568](https://doi.org/10.1137/24M1652568). Author publication list, ECCC metadata, and the proceedings citation were checked. The correction is recorded as a version-history fact; without a line-by-line comparison to the earlier PDF, this review does not claim which downstream statements the bug affected.

Primary sources: [ECCC record and revision history](https://eccc.weizmann.ac.il/report/2023/165/), [ECCC Revision 1 PDF](https://eccc.weizmann.ac.il/report/2023/165/revision/1/download/), [author publication page](https://www.rahulilango.com/), [SIAM journal DOI](https://doi.org/10.1137/24M1652568). The ECCC PDF was downloaded and text-extracted for this review after the web PDF renderer timed out; extraction covered all 50 pages. The full text, not just the abstract, supports the theorem statements below.

## Definitions and theorem statements

The paper defines MCSP on a truth table (T_f) of a Boolean function (f:{0,1}^n\to\{0,1\}), together with threshold (s) (§1.1, p. 3; formal circuit definitions §2.2, p. 16). The ordinary basis is fan-in-two AND and OR with NOT; size counts AND and OR gates. An (O)-oracle circuit adds gates that query (O(x)); its size counts AND/OR gates plus wires feeding oracle gates (§2.2, p. 16). In the core reduction, strings are interpreted as truth tables, and the promise target is the (O)-oracle circuit complexity threshold problem.

The paper’s formal statement (Theorem 6, §1.2.1, p. 10) says: there is a deterministic polynomial-time algorithm (A) such that, with probability one over a uniformly random oracle (O), (A^O) is a many-one reduction from ordinary 3-SAT to the promise problem on strings (x) that accepts when the (O)-oracle circuit complexity of (x) is at most θ(|x|), witnessed by a constant-depth circuit, and rejects when it is at least θ(|x|)+Ω(|x|\log|x|), for a function θ. Thus the result is a promise-gap hardness theorem in the **oracle-circuit** model, not an unconditional ordinary-circuit reduction.

Theorem 7 (same section and page) gives the corresponding time-bounded Kolmogorov-complexity promise theorem: for every polynomial (p(t)\ge t), a deterministic polynomial-time (A) is, with probability one over random (O), a many-one reduction from 3-SAT to strings (x) with YES condition (K_t^O(x)\le\theta(|x|)) and NO condition (K_{p(t)}^O(x)\ge\theta(|x|)+\Omega(|x|)), where (t) is polynomial in (|x|). The paper notes immediately after these statements that the hardness is for ordinary SAT rather than “SAT with oracle” because its proof uses non-relativizing properties of SAT, specifically PCP machinery (p. 11).

The abstract and §1.2 also state the underlying intermediate result: with probability one, a P/poly reduction takes an NP-hard hypergraph vertex-cover approximation problem to MCSP for circuits with access to a uniformly random oracle; this resolves a conjecture of Huang, Ilango, and Ren (STOC 2023). The formal theorem gives the more directly relevant 3-SAT promise reductions. The reduction’s internal route uses bounded-frequency set cover and pseudorandom/cryptographic proof-of-work structure (§§3–5); the lower-bound side counts candidate descriptions/circuits against the random oracle (§7). This is the proof architecture, not a substitute for the technical lemmas.

## Scope and limitations for this repository

- The theorem proves oracle-relative **decision promise-gap hardness**. It does not give an unrelativized Boolean circuit lower bound for a designated SAT marker string or other fixed PEqualNP function.
- The unrelativized SAT-to-MCSP/Kt statements in the abstract are heuristic candidate reductions obtained by instantiating the ideal oracle with real cryptographic hashes. The source does not prove that such an instantiation preserves the reduction.
- The model has oracle gates and a promise gap. A claimed transfer to ordinary (B_2) circuit size would require eliminating oracle queries and bounding the resulting circuit cost; no such transfer follows from this theorem.
- The paper’s reduction maps SAT instances to a threshold/promise instance. It does not establish a small circuit for a local exact marker-string map, nor a linear gate-count overhead that could be subtracted in a composition lower bound.
- Accordingly, this source is important decision-reduction and MCSP context, but it neither subsumes nor contradicts the repository’s exact-string SAT circuit-size statements, certificate-intersection rank theorem, distinction-deficit FPT result, or low-excess synthesis claims.

## Classifications and repository update

**Mathematical correctness:** The theorem statement and hypotheses above are read from the corrected full text; the proof was reviewed structurally but not independently reconstructed. **Publication status:** FOCS 2023 proceedings, ECCC Revision 1, and SIAM Journal on Computing 55(3) (2026). **Novelty relative to repository:** established oracle-MCSP hardness context; no direct transfer to the local no-oracle exact-string circuit model. The only revision fact asserted about the earlier version is the author’s recorded Section 6.2 multi-output Lupanov bug fix.

High-value use: when evaluating proposed SAT-to-MCSP reductions, keep the theorem’s oracle and promise parameters explicit. In particular, hash instantiation is a conjectural cryptographic route, not a proved bridge for local circuit-size lower bounds.

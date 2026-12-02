# Algebraic restrictions and formula shrinkage: Luna audit

**Date:** 2026-12-01. **Scope:** Re-check the strongest cited degree and random-restriction results against the repository’s use of shared binary DAGs, and record exact model boundaries. This supplements, rather than replaces, the consolidated note and the bounded-DAG follow-up.

## Established results relevant to the repository

### Boolean ANF degree and multiplicative complexity

The established degree lower bound is for multiplicative complexity: a Boolean function of algebraic degree d needs at least d-1 binary AND gates when XOR/affine operations are free. Here degree is the degree of the unique multilinear ANF over F2. Schnorr states the result for Boolean circuits and the basis AND, XOR, 1 (AAECC-6 proceedings, 1988; LNCS 357, published 1989, pp. 45–58, DOI [10.1007/3-540-51083-4_47](https://doi.org/10.1007/3-540-51083-4_47)); the full chapter was not accessible in this review. The full-text thesis of de Vreede (2020), Chapter 2 §2.1, printed p. 10 (PDF pp. 18–19), explicitly states Schnorr’s bound and defines the count as AND gates. Thus the theorem’s source status is: original publication metadata/abstract plus full-text secondary corroboration, not original-proof reviewed here.

For the repository’s complete binary basis B2 (all 16 two-input Boolean operations), the transfer is direct and has no extra gate-cost loss. If a gate computes h(u,v), its two-variable ANF is h(u,v)=c0+c1u+c2v+c3uv. When c3=1, compute w=u AND v with one AND and set the output to the affine form c0+c1u+c2v+w; when c3=0, the output is already affine and needs no AND. Translating gates in topological order preserves every signal, including arbitrary fan-out, because affine combinations of available signals are free in multiplicative complexity. Constants and NOT are affine and cost no AND. Consequently a B-gate B2 circuit gives an equivalent AND/XOR circuit with at most B AND gates. Writing MC(f) for the minimum AND count, MC(f)≤B, while Schnorr’s degree theorem says MC(f)≥deg(f)-1. Therefore, under the local total-internal-gate convention, B2-size(f)≥deg(f)-1. This applies to fan-in-at-most-two circuits over all binary operations; it does not claim the same inequality for a restricted basis unless every gate in that basis has a one-AND-plus-affine simulation. It is a function lower bound only and supplies no SAT-string reduction or degree-preservation statement for proper affine restrictions.

Affine restrictions need a separate check. An invertible affine coordinate change preserves degree, while restricting to a proper affine subspace can lower it. Carlet–Feukoua–Sălăgean’s 2025 theorem concerns homogeneous Boolean functions and characterizes degree drop after affine normalization by a hitting-set condition on the top-degree monomials; it is a structural theorem about the restricted function, not a circuit-size lower bound. In particular, retaining the number of live parameters does not imply retaining degree. For any use in a circuit elimination proof, verify the exact map is invertible/surjective with a right inverse before claiming degree preservation.

### De Morgan formula shrinkage

Håstad, “The Shrinkage Exponent of de Morgan Formulae is 2,” SIAM J. Comput. 27(1), 48–64 (1998), DOI [10.1137/S0097539794261556](https://doi.org/10.1137/S0097539794261556), defines a De Morgan formula as a binary AND/OR tree with literal leaves; size is number of leaves. Under the random restriction distribution R_p, each variable independently remains unset with probability (p), and otherwise is set to 0 or 1 with equal probability. The full author copy states expected remaining size (O(p^2(\log(1/p))^{3/2}L+p\sqrt L)) for a formula of (L) leaves (the refined bound quoted in Tal uses a logarithm capped by the formula-size scale). The proof handles unbalanced subformulas by bounding when a smaller side becomes constant, allowing deletion of a larger sibling. The theorem concerns the restricted formula’s leaf count, not the size of a DAG representation.

Tal, “Shrinkage of de Morgan Formulae by Spectral Techniques,” FOCS 2014, pp. 551–560, DOI [10.1109/FOCS.2014.65](https://doi.org/10.1109/FOCS.2014.65), full version ECCC TR14-048 Rev. 1, Theorem 1.2, improves the logarithmic factor: for every Boolean function f,

\[
\mathbb E_{\rho\sim R_p} L(f|_\rho)=O(p^2 L(f)+p\sqrt{L(f)}),
\]

where L(f|_\rho) is the minimum De Morgan formula leaf size. Both terms are tight up to constants for parity. Tal’s proof uses the formula/query-complexity connection (Q_2(f)=O(\sqrt{L(f)})) and spectral estimates for restrictions. This is a function-level minimum-formula statement; it does not say the original circuit’s own topology shrinks, or that one can preserve its sharing.

## Transfer to the repository’s DAG model

The only reviewed quantitative transfer is explicit unfolding. For a fixed connected, trimmed, single-output, fan-in-two DAG with (m) inputs, (B) gates, and edge-occurrence multigraph excess (e=B-m+1), the local cycle-space argument bounds the number of directed paths from any vertex to the output by (2^e), giving a De Morgan formula of size (O((m+B)2^e)). Apply Tal to that formula. Since minimum restricted DAG size is at most minimum restricted formula leaf size, this yields the derived upper bound

\[
\mathbb E_\rho C_{\mathrm{DAG}}(f|_\rho)
=O\!\left(p^2(m+B)2^e+p\sqrt{(m+B)2^e}\right),
\]

up to fixed size conventions. This is useful when (e) is small, but it pays for unfolding and is not native DAG shrinkage. It does not imply that restriction preserves the candidate’s excess, that the restricted minimum DAG has excess at most (e), or that arbitrary shared circuits shrink by (p^2) in gate count. Formula size counts repeated occurrences separately; DAG gate size counts a shared gate once.

Comparator-circuit wire shrinkage (Cavalar–Lu, ITCS 2022; expanded Algorithmica 2023) is a structural analogy only: their wire model and wire-to-gate conversion lemma are comparator-specific, and do not apply to arbitrary Boolean DAGs. Bounded fan-out is not interchangeable with cycle rank or local excess.

## Repository implication and open obligation

Reuse the degree-minus-one bound directly for full B2 by the one-AND-per-binary-gate simulation above, and use affine degree stability only after checking the exact affine map and top-ANF cancellation. Use Tal as the strongest reviewed formula benchmark. The local excess-sensitive unfolding gives a valid formula-paid consequence; a theorem that avoids the (2^e) blow-up and directly bounds restricted shared-DAG gate count remains open in this review. No conclusion about certificate-intersection rank, distinction-deficit FPT, or low-excess synthesis follows without an explicit reduction.

**Classifications:** mathematical correctness: established cited results, source-reviewed at the stated sections; local unfolding corollary is a separate repository argument, not verified by this review. Publication: Håstad and Tal are peer-reviewed FOCS/SIAM results; Carlet–Feukoua–Sălăgean is a published journal article; comparator results are published proceedings/journal work. Novelty: no originality claim; repository-specific DAG-excess transfer remains an unresolved extension.

## Review depth and limitations

Full-text review was conducted for Håstad’s author copy (definitions, restriction model, proof structure and theorem statement), Tal’s ECCC revision (definitions, main theorem and proof framework), and Carlet–Feukoua–Sălăgean’s relevant theorem sections as described in the repository source ledger. The multiplicative-complexity degree theorem is independently elementary, but Schnorr’s original chapter remains unavailable in the repository review; the cited full-text thesis is corroboration. This audit is not an independent reconstruction of the published proofs and does not prove the local path-count/unfolding lemma.

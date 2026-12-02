# Algebraic restrictions and formula shrinkage

*Bounded source review · 2026-12-01 · theorem statements and model boundaries.*

## Keep the models and ranks distinct

- Algebraic degree of a Boolean function means degree of its unique algebraic normal form (ANF) over \(\mathbb F_2\).
- Multiplicative complexity charges AND gates in an \((\mathrm{AND},\mathrm{XOR},1)\) circuit; XORs, constants and affine output processing are free. This is different from total gate count in the repository's \(B_2\) circuits, even though any AND count is a lower bound on total gates after the model transfer is justified.
- An affine restriction is a substitution to a subspace (possibly proper), and can lower degree. An invertible affine coordinate change preserves degree; a surjective affine map with a right inverse preserves the degree/multiplicative complexity of a composed function under free affine operations.
- The repository uses several unrelated “rank/affine” quantities: \(\mathbb F_2\)-rank of certificate/port matrices, rational affine hulls of certificate rows for exact completion, affine parameter maps over \(\mathbb F_2\) in gate elimination, and Boolean ANF degree. No one of these is automatically the other.
- Formula shrinkage is about binary De Morgan **trees** whose size is number of literal leaves. A DAG with sharing may unfold to an exponentially larger tree. Formula shrinkage theorems do not bound restricted DAGs unless a proved conversion charges that unfolding or a new fan-out-sensitive theorem is supplied.

## Algebraic degree and multiplicative complexity

In an AND/XOR circuit with \(k\) AND gates, the output ANF has degree at most \(k+1\), so \(MC(f)\ge \deg(f)-1\). Direct induction proves the bound: affine input/output operations preserve or do not increase degree; an AND of two intermediate polynomials can increase the maximum degree by at most one for each newly introduced nonlinear product, since each earlier AND symbol occurs at most once in a squarefree ANF monomial. This applies to shared circuits and arbitrary fan-out. It is a bound on AND gates, not the exact total \(B_2\) size.

Schnorr's “The Multiplicative Complexity of Boolean Functions,” AAECC-6 (1988), LNCS 357 (published 1989), pp. 45–58, DOI [10.1007/3-540-51083-4_47](https://doi.org/10.1007/3-540-51083-4_47), is the classical source cited for the degree-minus-one estimate. Its publisher abstract defines (L(f)) as the number of binary AND gates over ((\land,\oplus,1)) and says it relates this to the dimension of the dual domain; the chapter's full mathematical text was not accessible. A later full-text thesis repeats the Boolean degree theorem with the same model and attribution (de Vreede 2020, Chapter 2 §2.1, thesis pp. 10–11), but is corroboration rather than a substitute for Schnorr's proof.

Boyar, Peralta and Pochuev, “On the Multiplicative Complexity of Boolean Functions over the Basis (AND, XOR, 1),” *Theoretical Computer Science* 235(1), 43–57 (17 March 2000), DOI [10.1016/S0304-3975(99)00182-6](https://doi.org/10.1016/S0304-3975(99)00182-6), define multiplicative complexity as minimum binary AND count with XOR/NOT available. The publisher abstract reports an asymptotic counting lower bound and constructive upper bounds, but the article's complete mathematical text was not obtained. A later full paper by Sönmez Turan (BFA 2022; IACR ePrint 2022/1077) attributes and describes their exact counting argument: for (n)-variable Boolean functions with multiplicative complexity (k), λ(n,k) is at most (2^{k^2+2k+2kn+n+1}) (its §3.1, PDF p. 3). This is a count of functions represented by circuits, not an explicit lower bound for a named function. Sönmez Turan's Theorem 3.1 improves that count by identifying equivalent AND-gate operand descriptions (including operand swap and affine/XOR identities), with a reported factor (24) saved per AND gate (PDF pp. 3–4). The original BPP theorem proof remains unavailable in this review; see the source-specific audit.

**Model boundary:** these are AND/XOR/NOT multiplicative-complexity results with unbounded-fanin XOR (equivalently free affine linear processing) and binary AND. They do not establish a lower bound on the repository's total (B_2) gate count or on a PEqualNP SAT-string language. The generic ANF-degree bound transfers only as a lower bound on AND gates in its model; a (B_2) or encoding transfer needs a separate reduction preserving the cost measure.

### Repository comparison: protected incidence core

The local [`protected_hard_incidence_degree`](../../sat-search/results/protected_hard_incidence_degree/README.md) record proves for its complete fixed-metadata satisfiability function \(H(g,\ell)\), \(g\ge2\), exact ANF degree \((3g-1)\ell\). It then uses affine right-inverse transfer to show \(MC(H\circ L)=MC(H)\) when \(L\) is a surjective affine projection and affine gates are free, yielding at least \((3g-1)\ell-1\) surviving nonlinear AND IDs. Its proof handles coordinates and clause slots by parity cancellations in the Boolean ring. It explicitly does **not** improve the checked unrestricted lower bound: this is a nonlinear-gate reserve at a selected elimination snapshot, and adding it to selector/elimination costs would double-count units.

The generic degree-versus-AND bound is established. The exact degree calculation, protected core selection, and interaction with the local elimination ledger are internal results with the evidence grades in that README; external novelty is unresolved. Transfer to a cost model that charges XORs cannot use a dense affine right inverse at zero cost.

## Affine subspace degree stability

Carlet, Feukoua and Sălăgean, “The Stability of the Algebraic Degree of Boolean Functions when Restricted to Affine Spaces,” *Designs, Codes and Cryptography* 93, 4799–4832 (published 31 July 2025), DOI [10.1007/s10623-025-01702-z](https://doi.org/10.1007/s10623-025-01702-z). Earlier arXiv version: [arXiv:2409.20211](https://arxiv.org/abs/2409.20211), submitted 30 September 2024. **Full text reviewed:** definitions and affine-equivalence lemmas; Theorem 2; Lemma 9; Theorems 9–10.

They define a degree-drop space as an affine subspace \(A\) with \(\deg(f|_A)<\deg(f)\), and degree stability by the largest codimension with no degree-drop space. Their Theorem 2 assumes a **homogeneous** Boolean function \(f\) of degree \(r\): it has a codimension-\(k\) degree-drop affine space iff, after an affine change of variables and addition of lower-degree terms, its top homogeneous component has every degree-\(r\) monomial meeting one of \(x_1,\ldots,x_k\) (journal §4, Theorem 2). Lemma 5 shows affine degree-drop can be tested on the parallel linear subspace. Lemma 9: for a degree-\(r\) function and affine codimension-\(k\) space \(A\), its \((r-1)\)-rank parameter after restriction is at most \(\min(n-k,\mathrm{rank}_{r-1}(f))\). Theorem 9 gives exact stability \(p-1\) for a direct sum of \(p\) disjoint degree-\(r\) monomials, under \(2\le r<n\), \(2\le p\le\lfloor n/r\rfloor\). Theorem 10: a symmetric function of degree \(2\le r\le n-2\) has no degree-drop hyperplane for even \(r\), and exactly one degree-drop linear hyperplane (the all-ones equation) for odd \(r\).

These are Boolean-function restriction/structure theorems, not circuit lower bounds. Theorem 2 is particularly useful as a restriction audit: a candidate affine fixing can kill all top-degree monomials precisely when they all intersect a \(k\)-coordinate set in some affine-equivalent top form. It is not enough to preserve the number of free variables; the top ANF may vanish by cancellation. For the local protected core, a **surjective** map with right inverse preserves the full function's degree and multiplicative complexity, whereas a proper subspace restriction may lower degree. This distinction should appear at every affine projection step.

### Affine dispersers and current gate elimination

An affine disperser for dimension \(d\) is a Boolean function nonconstant on every \(d\)-dimensional affine subspace. It is a nontriviality guarantee under affine restrictions, not an algebraic-degree promise. Mishra–Santhanam, ECCC TR26-260 Revision 1 (2026), prove that any polynomial-time computable \(d\)-dimensional affine disperser has \(B_2\) circuit size at least \(4n-10d\); given a smaller circuit, their constructive gate-elimination algorithm finds a counterexample in time \(\mathrm{poly}(n,2^d)\) (Theorem 4.1, pp. 20–21). Li's explicit \(d=O(\log n)\) disperser supplies the \(4n-O(\log n)\) theorem. The model is \(B_2\), arbitrary fan-in-at-most-two Boolean gates, unrestricted fan-out/depth, total internal gates. The report's independent-parameter map and reparameterization are much stronger than fixing original inputs one by one; see [recent explicit lower bounds](recent-explicit-lower-bounds.md).

The local affine-completion algorithm instead reasons over rational affine hulls of fixed certificate rows: a read-once certificate family's rational hull intersects the Boolean cube exactly in that family, with a product induction for AND and a block-coefficient argument for disjoint unions. This compression is sound for fixed exact rows, not over \(\mathbb F_2\); three singleton vectors span their sum in characteristic two. It is a feasibility-completion method over a certificate family, not a disperser or a circuit lower-bound argument. The local \(\mathbb F_2\)-affine gate-elimination maps and rational completion hulls are separate proof objects.

## Formula shrinkage under random restrictions

Håstad, “The Shrinkage Exponent of de Morgan Formulae is 2,” *SIAM Journal on Computing* 27(1), 48–64 (1998), DOI [10.1137/S0097539794261556](https://doi.org/10.1137/S0097539794261556). **Full text reviewed:** model, random restriction, theorem and proof framework (17-page author copy; journal pagination 48–64).

For a binary De Morgan formula \(F\) with \(L\) literal leaves, a \(p\)-random restriction independently leaves each variable live with probability \(p\), otherwise fixes it to 0 or 1 uniformly. Theorem 1.1 (as quoted in Tal's later paper) gives
\[
\mathbb E_\rho[L(f|_\rho)] = O\!\left(p^2\left(1+\log^{3/2}\min\{1/p,L(f)\}\right)L(f)+p\sqrt{L(f)}\right).
\]
Håstad's proof establishes exponent 2 up to logarithmic factors. It uses careful analysis of balanced and unbalanced subformulas, including the probability that a small subformula is forced to a constant so a large sibling can be removed. Formula size is leaves in a tree; constants are free after restriction. Parity shows both \(p^2L\) and \(p\sqrt L\) terms are necessary up to logarithms.

Tal, “Shrinkage of de Morgan Formulae by Spectral Techniques,” FOCS 2014, pp. 551–560, DOI [10.1109/FOCS.2014.65](https://doi.org/10.1109/FOCS.2014.65); full version ECCC TR14-048 Rev. 1. **Full text reviewed:** Theorems 1.1–1.2, proof overview, and Andreev application (ECCC pp. 1–4).

Tal removes Håstad's logarithmic factor: for every Boolean \(f\),
\[
\mathbb E_{\rho\sim R_p}[L(f|_\rho)] = O(p^2L(f)+p\sqrt{L(f)}).
\]
Both terms are necessary by parity, so the shrinkage exponent is exactly 2 in this model (Theorem 1.2, p. 2). The proof combines spectral/Fourier estimates with quantum query complexity: \(Q_2(f)\le O(\sqrt{L(f)})\), plus bounds on restriction behavior; it yields an explicit \(P\)-function with formula-size lower bound about \(\Omega(n^3/(\log^2 n\log\log n))\) as stated in the report. Tal's theorem strictly improves Håstad's logarithmic factor, but the ​\(p\sqrt L\) term remains indispensable.

### Formula-versus-DAG boundary

Neither shrinkage theorem applies natively to a circuit DAG. If a gate's output has high fan-out, restriction may simplify one consumer while leaving others, and formula simplification cannot identify a common sub-DAG. A generic depth-\(d\), fan-out-\(r\) unfolding bound can grow like \(r^d\). Under the repository's more specific connected, trimmed, single-output, fan-in-two multigraph convention, however, cycle rank \(e=B-m+1\) gives at most \(2^e\) directed paths per vertex to the output, hence an explicit \(O((m+B)2^e)\) formula expansion. This permits a formula-paid transfer when \(e\) is small; it is not a native DAG shrinkage theorem.

The repository's Andreev-projection analysis already treats formula shrinkage as a tree-only comparison and identifies unsharing as a gap. Action: use Tal/Håstad only as a formula baseline or for a separately proved formula extraction; seek a restriction theorem parameterized by DAG excess / port occurrences to support shared-circuit arguments. The local regional decomposition may offer a route: restrict each read-once region and charge surviving repeated ports, but a valid amortized estimate across interacting regions is open.

The [Luna bounded-DAG follow-up](../reviews/bounded-dag-shrinkage-luna-followup.md) checked Tal's full theorem alongside Cavalar–Lu's comparator-wire shrinkage. Applying Tal after the excess-specific unfolding gives an expected minimum restricted DAG size bounded by \(O(p^2(m+B)2^e+p\sqrt{(m+B)2^e})\), under the stated local assumptions. Comparator wire bounds rely on a separate gate model and structural lemma; no native arbitrary-DAG excess-sensitive restriction theorem was located.

## Research comparison and actionable boundaries

| Internal result or method | External theorem reused | Boundary / next proof obligation |
|---|---|---|
| Full-\(B_2\) function lower bound from ANF degree | Every binary Boolean gate is one AND plus an affine form, so a \(B\)-gate \(B_2\) circuit gives an AND/XOR circuit with at most \(B\) ANDs; Schnorr’s \(MC(f)\ge \deg(f)-1\) yields \(B_2\text{-size}(f)\ge \deg(f)-1\) | Applies to the complete 16-operation fan-in-two basis with affine operations/constants free; affine restrictions can lower degree, and this is not a SAT-string reduction |
| Affine-completion of exact certificate rows | No degree theorem; rational affine hull/cube intersection fact is local | Keep rational hull distinct from \(\mathbb F_2\)-linear spans and ANF degree |
| Gate elimination on changing affine parameter space | Affine disperser nontriviality; Mishra–Santhanam \(4n-10d\), constructive refuter | Their \(B_2\) model and parameter-potential proof are different from local certificates; model transfer needed |
| Formula shrinkage | Tal (O(p^2L+p\sqrt L)), improving Håstad | Applies to formula trees only; shared DAG result needs explicit fan-out/excess accounting |

### Source classifications

Schnorr’s multiplicative-complexity degree bound is source-grounded through the full-text de Vreede thesis because the original chapter was inaccessible; the elementary one-AND simulation transfers it to the complete local \(B_2\) basis. Tal's/Håstad's formula theorems are established. Carlet–Feukoua–Sălăgean's affine stability results are published Boolean-function theorems, not circuit bounds. Mishra–Santhanam Rev. 1 and the local protected-core result are separate B2 gate-size/elimination claims with the report/local evidence statuses recorded separately. The local rational affine completion remains an internal mathematical claim, with the finite differential replay and scope documented in `NOTES_COMPLETE_FRONTIER.md`; external prior art for that exact affine-hull/cube intersection lemma was not identified in this bounded review.

Persistent bibliographic/review records are in [`algebraic-restrictions-and-formula-shrinkage.sources.jsonl`](algebraic-restrictions-and-formula-shrinkage.sources.jsonl).

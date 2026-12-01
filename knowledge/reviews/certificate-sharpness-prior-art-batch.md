# Certificate-intersection rank and sharpness: prior-art audit

**Review date:** 2026-12-01. **Scope:** independently test whether established monotone formula rank methods subsume the local certificate-intersection port-rank inequality, global (3e-1) rank bound, or the guarded all-(e) sharpness construction. Read the local source audits and theorem statements first; then reviewed Pudlák's ECCC note and the full theorem exposition/citation chain in Jukna's Boolean-function-complexity text. No local proof or construction was rebuilt in this pass.

## Local statements being compared

The repository records two related but separate claims.

1. For a complete monotone function and a fixed read-once tree region produced by cutting repeated DAG wires, projected certificate pairs give a residual matrix (D[A,B]=1-|A\cap B|) when the pair is compatible ((|A\cap B|\le1)). Each incoming port occurrence induces an all-one rectangle; the local proof claims these rectangles partition the 1-cells, hence (mathrm{rank}_{\mathbb F}(D)\le p) for every field, where (p) is the number of incoming port occurrences.
2. For the global minterm/maxterm matrix (H[S,T]=|S\cap T|-1), a certificate-intersection DAG argument claims (mathrm{rank}(H)\le3e-1) for positive excess (e=B-m+1). A guarded family claims (6e+1) essential variables, (7e) monotone binary gates, and a selected GF(2) minor of rank (3e-1), making that rank upper bound tight and yielding a (7e)-gate optimum.

The local audits mark the projection-to-port proof and the all-(e) construction as not independently/formally verified. Existing recorded finite checks through (e=12) are not a symbolic proof.

## Closest established rank theorem: locally intersecting certificate pairs

Pavel Pudlák, “Monotone complexity and the rank of matrices,” ECCC TR02-007 (preliminary version dated 2001-12-28; report page dated 2002-01-14), defines families (A) of 1-terms and (B) of 0-terms of a monotone function. The pair is **locally intersecting** when every (b\in B) splits as (b=b_0\cup b_1) so every (a\in A) intersects exactly one part. For field elements (z_0,z_1), the associated matrix records which part is hit. Theorem 1 gives monotone circuit depth at least \(\log\operatorname{rank}R\); the text also states rank (R) lower-bounds monotone formula size (PDF pp. 1–3, especially pp. 2–3). Theorem 2 gives the analogous monotone span-program size lower bound. This note says it is deriving known span-program lower bounds, not claiming new lower bounds.

The closest precise formulation is Jukna, *Boolean Function Complexity: Advances and Frontiers*, full draft V7, §7.3, Definition 7.6 and Lemma 7.7 (PDF pp. 205–206): for monotone (f), selected 1-terms (A), selected 0-terms (B), and locally intersecting pair, the matrix (D_{A,B}) has entries 0/1 according to which part (b_0) or (b_1) is intersected, and

\[
L_+(f)\ge\operatorname{rk}_{\mathbb F_2}(D_{A,B}).
\]

The proof is the rectangle-rank method: each positive monochromatic subrectangle has rank at most one because a common certificate-intersection variable (i) splits the columns according to whether (i\in b_0) or (i\in b_1) (pp. 205–206). For the local region, the natural identification is (b_0=) primary leaves and (b_1=) port leaves. If the region's projected certificates satisfy the same single-intersection condition in the expanded read-once tree, then (D_{A,B}) is exactly the local residual matrix: its entry is 1 precisely when the pair's unique common leaf is a port, equivalently when the primary projections are disjoint. The lemma's proof then gives the stronger port-only count: primary-leaf rectangles contain no 1-cells, so every 1-cell is partitioned only among port-leaf rectangles, yielding \(\operatorname{rk}(D)\le p\).

**Prior-art assessment:** the matrix-rank-versus-read-once-region argument is not new as a general technique. Under the explicit translation above, the local rank-to-port inequality is a specialization/corollary of the established locally-intersecting-pair rank lemma and its proof. The source does not state the repository's DAG cut construction, global projection compatibility, port-occurrence accounting, or excess aggregation. Those translation obligations remain local proof obligations, so the literature result alone does not validate the repository implementation or theorem.

## Rank caps for the locally-intersecting matrix class

Anna Gál's ECCC comment #1 to TR02-007 (accepted 2002-02-04) answers Pudlák's open question: the rank of the associated “which part is hit” matrix for any locally-intersecting pair on an (n)-element universe is at most (n^{O(\log n)}). The ECCC comment page is abstract-level evidence for this scope. The full proof is presented in Jukna V7, Lemma 7.12 (PDF p. 209): each of the (2n) predicates “(i\in a\cap b_0)” or “(i\in a\cap b_1)” is a monochromatic submatrix; covering the matrix by (t=2n) monochromatic submatrices can be refined to (O(t^2\log t)) monochromatic submatrices, giving the stated quasipolynomial rank cap. The result bounds the maximum rank available to this broad matrix method; it does not refute any local finite rank formula.

This cap does not contradict the guarded family. At (n=6e+1), its claimed rank (3e-1=\Theta(n)) lies far below (n^{O(\log n)}). It is also not an all-(e) certificate for the family. Rather, it is useful context: extremal constructions for the generic locally-intersecting rank method cannot exceed the known quasipolynomial envelope in (n), while the local theorem predicts a much sharper linear envelope in the separate structural parameter (e\ll n).

## What remains unmatched

| Local claim | Closest literature | Exact relation | Status after this audit |
|---|---|---|---|
| Rank of one residual (D) is at most its region's port occurrences | Gál–Pudlák locally-intersecting rank lemma; Jukna Lemma 7.7 | Appears to be a direct specialization once the cut-region certificate projections are shown to form 1-/0-terms and the single-intersection property holds in the occurrence-expanded tree. The proof allocates only 1-cells to port leaves. | **Established method / local corollary likely subsumed.** Need an explicit written reduction with the exact port-occurrence and certificate conventions before treating the local proof as independently closed. |
| (operatorname{rank}(H)\le3e-1) for the full global minterm/maxterm excess matrix | Read-once singleton intersection, rank/rectangle bounds, Gál–Pudlák formula method, generic DAG-like MonBit characterization | None of these reviewed sources gives the stated (3e-1) inequality as a function of DAG excess. Formula lower bounds control formula/rectangle size; DAG-like KW characterizes circuit size but has no stated rank-to-(e) conversion. | **No subsumption or contradiction found.** The symbolic proof remains a local obligation. |
| Guarded rank-tight family with (n=6e+1), (B=7e), selected rank (3e-1) | Generic full-rank disjointness matrices and locally-intersecting rank constructions (Gál–Pudlák) | Classical constructions show that large-rank disjointness matrices can arise in monotone formula/span-program lower bounds, but do not realize this guarded circuit family, gate count, or rank/excess equality. | **Novelty unresolved.** Existing finite checks are not proof of the all-(e) statement. |
| Regional aggregation (e\ge\max(k-1,\sum_i p_i-k+1)) | Tree-formula rectangle partition; standard excess/cycle-rank graph identity | Literature method supplies a rank lower bound per local read-once region, conditional on its hypotheses. It does not sum region port lower bounds or establish the excess identity for the repository's graph convention. | **Local structural combination remains unlocated and not independently verified.** |

## Other equivalent formulations and negative boundaries

- Gurvich's theorem, as restated in KLN+W 1993 Theorem 1.1, says a complete monotone function depending on all variables is read-once iff every minterm/maxterm pair intersects in exactly one variable. This is the zero-excess/tree boundary; it does not state a quantitative (3e-1) deviation rank bound.
- Khrapchenko's method and later monotone-formula rank arguments use matrix rank to lower-bound formula size through rectangle decompositions. They are close proof techniques but a formula-size bound does not by itself count only shared-wire ports or give a DAG-excess inequality.
- Karchmer–Wigderson 1990 characterizes monotone circuit depth by the minterm/maxterm intersection game. Sokolov 2017 and Garg–Göös–Kamath–Sokolov 2018 supply dag-like circuit-size/rectangle-DAG characterizations. These invalidate any blanket assertion that communication characterizations only see formulas/depth, but none reviewed gives a local matrix-rank bound in terms of (B-m+1).
- Pudlák's and Gál–Pudlák's local-intersection matrices distinguish the unique part hit. They are not literally the full matrix (H[S,T]=|S\cap T|-1); the local residual (D) matches only after the local cut and its primary/port split are established.
- The general incidence factorization (|S\cap T|=X Y^T) gives (operatorname{rank}(H)\le m+1) for (m) coordinates, independent of gate count. This elementary bound is weaker than (3e-1) in the low-excess regime and neither proves nor contradicts it.

## Actionable next work

1. Formalize the region reduction to Gál–Pudlák Lemma 7.7: define the expanded region function, the selected (A,B) terms, the two parts of every negative term, prove exactly-one intersection, and identify 1-cells with a port leaf. This may replace bespoke rectangle prose for the local (\operatorname{rank}(D)\le p) step.
2. Keep the global (3e-1) matrix (H) proof separate from the local Gál–Pudlák corollary. Audit every cancellation and the first-repeated-wire case; the local lemma does not discharge that rank decomposition.
3. For the guarded family, derive a symbolic triangular/block form of the actual minor and prove certificate minimality and essentiality for all (e); report the existing finite checks only as computational evidence until then.
4. Search whether cross-region rank, ordered-port structure, or exact rectangle-partition lower bounds yield stronger bounds than summing independent local ranks. Gál–Pudlák's quasipolynomial cap only controls the generic matrix method in terms of (n), not the repository parameter (e).

## Search and review coverage

Searches used “minterm maxterm rank matrix monotone formula,” “certificate intersection monotone circuit rank,” “locally intersecting pair disjointness matrix,” “read-once region port rectangle rank,” and citations from Pudlák TR02-007, the KLN+W read-once theorem, and monotone-KW/rectangle-DAG sources. Full theorem-level text was reviewed for Pudlák TR02-007 Theorems 1–2, Jukna V7 Lemma 7.7 and Lemma 7.12, and the local repository audits. Gál's 2002 ECCC comment was reviewed at abstract/metadata level only; its proof was not independently accessed. The Gál–Pudlák 2003 journal DOI and publication metadata were verified, but the closed publisher text was not reviewed directly; theorem details are attributed only where supported by the ECCC version or the full Jukna exposition. Search non-hits are not originality evidence.

**Publication-history caveat:** bibliographic records identify a one-page erratum to the Gál–Pudlák IPL paper at *Information Processing Letters* 88(5):257 (2003). Its correction content was not accessible in this pass. The comparison therefore treats the 2003 journal text as metadata/abstract-only and grounds theorem details in Pudlák's ECCC preliminary text and Jukna's full exposition; check the erratum before relying on any claim specifically attributed to the final journal version.

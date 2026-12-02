# Independent Luna follow-up: certificate-rank equivalences

**Date:** 2026-12-01. **Scope:** bounded independent citation-chain and terminology pass for the guarded rank-tight certificate-intersection family and the claimed global `rank(H) ≤ 3e−1`. This is a literature audit, not a proof check or originality claim. Only the candidate theorem below adds a source trail; other hits largely overlap prior audits.

## Target and comparison boundary

Repository target: complete monotone Boolean functions represented by binary AND/OR DAGs, with `H[S,T]=|S∩T|−1` indexed by the full minterm and minimal-zero-certificate families, and excess `e=B−m+1`. The global claim is `rank(H)≤3e−1` for `e>0`. A claimed tight family uses chained/guarded copies of `W(v)=b∨(a∧(c∨v))`, with `6e+1` essential inputs, `7e` gates and a selected GF(2) minor of rank `3e−1`. The family is recorded as finite-checked through `e≤12`; that does not prove its all-`e` statement. A separate regional statement projects selected certificates to a read-once region and uses one rectangle per port occurrence to show `rank(D)≤p`, where `D[A,B]=1−|A∩B|` under the local `|A∩B|≤1` condition. Details/model caveats are in `NOTES_PORT_CERTIFICATES.md` and `NOTES_COMPLETE_FRONTIER.md`.

## Fresh adjacent theorem: rank lower bounds for rectangle covers

Satyanarayana V. Lokam, “Complexity Lower Bounds using Linear Algebra,” *Foundations and Trends in Theoretical Computer Science* 4(1–2) (2008), pp. 1–155 (copyright 2009), DOI [10.1561/0400000011](https://doi.org/10.1561/0400000011). Publisher-format full text: [PDF](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf). Metadata/front matter and relevant mathematical sections were read in full.

- Section 6.2.1, Lemma 6.7 (printed pp. 120–121): for rectangle cover `C` of `P×Q` and any matrix `A` over a field, `α(C) ≥ rank(A)/max_{R∈C} rank(A_R)`, where `α` is the minimum size of a disjoint cover embedded in `C`. In particular, if each restricted rectangle matrix has constant nonzero entries, then `α(C)≥rank(A)`. The proof writes `A` as a sum over a minimum disjoint refinement and applies rank subadditivity (PDF lines 2611–2631).
- Theorem 6.9 (printed p. 122) applies rectangle-cover complexity to formula size: general formula size is lower-bounded by the canonical-cover parameter; monotone formula size is lower-bounded by the monotone canonical-cover parameter. The circuit basis is AND/OR/NOT generally and AND/OR for monotone formulas. This is a formula result, not a DAG sharing/excess bound (lines 2654–2674).
- Section 7.2, Lemma 7.3 (printed p. 137) repeats the rank-over-rectangle-cover lower bound for the span-program cover parameter (lines 2980–2996).
- The same section gives a useful reverse construction (printed p. 138): given a matrix with a small monochromatic rectangle cover, turn each rectangle into a variable; each column becomes a minterm and each row a maxterm. This yields a monotone function whose canonical cover contains the chosen rectangles and whose monotone span-program complexity is at least the matrix rank (lines 2998–3007). The paper then applies it to a disjointness matrix.

**Relation to our claims:** this supplies a broad rank/rectangle-cover principle and an adjacent matrix-to-minterm/maxterm construction, but not the local port projection or global rank upper bound. The regional proof uses the reverse direction of the cover relationship: circuit structure supplies a partition of residual-matrix 1-cells by port occurrences, whence rank is at most the partition count. Lemma 6.7 is compatible context but not needed to establish that rank upper bound. Theorem 6.9 concerns formula size; it cannot be transferred to DAG excess without an explicit reduction. The reverse construction is not the guarded `W` family and gives no `6e+1`, `7e`, or `3e−1` relation.

## Equivalence search and boundaries

Search terms included certificate/minterm–maxterm intersection matrices, one-intersection set systems, residual `1−|A∩B|`, rank and biclique partition, monotone KW DAGs, read-once/branch programs, circuit excess, and the exact token `3e−1`. This pass found no primary theorem stating the exact global `rank(H)≤3e−1`, no theorem with the `6e+1` / `7e` / rank-`3e−1` guarded parameters, and no equivalent parameterization of that construction.

The strongest match remains the established locally-intersecting set-pair rank method of Pudlák / Gál–Pudlák as fully stated in Jukna V7 Lemma 7.7, already analyzed in `certificate-sharpness-prior-art-batch.md`: conditional on the local certificate split and exactly-one-intersection hypotheses, its rectangle proof subsumes the general local projection-to-port rank argument. It does not supply the graph cut, the global minterm/maxterm matrix decomposition, regional aggregation, or any rank-to-`e` inequality. Monotone KW/DAG and biclique-partition results in `rank-tight-family-equivalence-audit.md` likewise characterize neighboring objects but do not bridge to the claimed global bound or guarded family. This pass uncovered no different theorem-level citation chain that changes those conclusions.

| Repository claim | Literature relation after this independent pass |
|---|---|
| Local projected residual rank bounded by number of port occurrences | Likely specialization of the locally-intersecting rank lemma under the explicit region translation already described in the prior audit; rectangle-cover rank lemmas are adjacent framework, not a new subsumption. |
| Global `rank(H)≤3e−1` | No equivalent theorem found in this bounded search. Formula cover bounds, KW DAG characterizations, and generic locally-intersecting rank bounds do not imply it. |
| Guarded all-`e` family and sharpness | No matching published construction located. Search non-hit is not originality evidence; symbolic all-`e` proof remains necessary. |

## Review status and action

Lokam: **full-text review**, including front matter and Lemma 6.7, Theorem 6.9, Lemma 7.3 and the reverse construction; publication metadata and DOI checked in the source itself. The existing closest locally-intersecting-pair record is full theorem-level review via Pudlák's ECCC text and Jukna's full exposition; Gál's comment / journal publication caveats remain as recorded in the prior batch. Search-result hits not followed into theorem text were not used as mathematical evidence. The no-match is deliberately bounded to these formulations and query families.

Actionable reuse: keep the regional port proof phrased as a cell partition plus rank subadditivity, and separately write the reduction to Jukna Lemma 7.7 to make its hypotheses auditable. Keep the global rank/excess proof and symbolic guarded-family proof as independent obligations; neither Lokam's formula theorem nor his matrix-to-function construction discharges them.

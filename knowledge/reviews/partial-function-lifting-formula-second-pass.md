# Partial-to-total formula lifting: exact size identity and limits

**Review date:** 2026-12-01. **Scope:** full-text review of Ilango's FOCS 2021 paper and full version, especially the partial-to-total extension Definition 7, Proposition 8, Lemma 9, ETH hardness Theorems 15–17, and search-to-decision Theorem 5. This supplements the existing partial-MCSP review; it does not replace it.

## Exact identity for a weighted total extension

Rahul Ilango, “The Minimum Formula Size Problem is (ETH) Hard,” FOCS 2021, pp. 427–432, DOI [10.1109/FOCS52979.2021.00050](https://doi.org/10.1109/FOCS52979.2021.00050). Expanded full version: author-hosted manuscript at [MFSP-hard.pdf](https://www.rahulilango.com/papers/MFSP-hard.pdf). The result was later published in the *SIAM Journal on Computing*, special section FOCS 2021, DOI [10.1137/22M1481579](https://doi.org/10.1137/22M1481579), published online 2025-05-22. The conference article and full-version proof sections were read. Journal metadata and abstract were checked; journal full text was not accessible in this pass.

Let `γ:{0,1}^n->{0,1,*}` be a partial Boolean function. Let `L(γ)` be the minimum number of leaves in a De Morgan formula agreeing with `γ` on defined inputs, and let `g*:{0,1}^n->{0,1}` be the indicator of the star set. Ilango defines a total function `Extend[γ,s]` on `n+2s` inputs. **Lemma 9 (full version, §3, PDF pp. 7–11):** if no constant function agrees with `γ` and `s >= min{L(γ),L(g*)}`, then

`L(Extend[γ,s]) = L(γ) + L(g*) + 2s`.

Proposition 8 gives the upper bound without the nonconstant/large-enough hypotheses; Lemma 9 proves the matching lower bound. The proof restricts an assumed small formula by setting all but one weighted `y` and one weighted `z` variable to zero. Leaf-count lower bounds for the `x`, `y`, and `z` groups force some surviving weighted variables to occur exactly once, reducing to the `s=1` lemma. The `s=1` argument decomposes any formula into parts associated with the two weighted inputs and uses leaf counts to recover a completion of `γ` and a formula for the star indicator. The construction adapts Buchfuhrer–Umans leaf weighting: replacing a variable by an OR of `s` fresh variables makes repeated reads pay for multiple leaves.

**ETH hardness.** Ilango's cited 2020 result implies no deterministic `N^{o(log log N)}` algorithm for partial De Morgan formula minimization under ETH, even with its size threshold at most `O(n^10)` (full-version Theorem 16 and Corollary 18; PDF pp. 11–12; also published as Ilango, FOCS 2020 / SIAM J. Comput. 53(6), DOI 10.1137/20M1383562). The exact extension identity reduces its promised partial-function decision task to total MFSP and yields the same time lower bound for MFSP. The same paper proves a polynomial-time exact search-to-decision reduction for MFSP (Theorem 5, full version §1.3, pp. 5–6 and its construction in §5). These are formula results; the basis AND/OR/NOT and leaf count are essential to the proof. The author notes that extension to the full two-input Boolean basis is unclear.

## What transfers to our research

The identity is a strong construction pattern for converting a partial specification into a total Boolean function while preserving a precisely calibrated optimum. It may help design completion gadgets if the target is formula complexity and one can afford the dimension increase. It does **not** provide a transformation preserving minimum shared-DAG gate count or local edge excess: a De Morgan formula is a tree, the measure is leaves, and the extension adds `2s` weighted inputs, multiplying its truth-table length by `2^{2s}`. The proof's no-constant-completion condition and `s >= min{L(γ),L(g*)}` must also be preserved.

For the repository, this is complementary to local complete-frontier and sparse partial-label constructions. It does not subsume the repository's exact-`s=0` zero-sharing reduction or establish hardness for local PEqualNP marker strings. Any proposed use must state a size-preserving translation to the exact gate basis and count, bound the truth-table/marker-string length after the extra variables, and prove the relevant completion predicate (especially star-set complexity) meets the lemma's hypotheses.

## Evidence and classifications

| Result | Correctness review | Publication status | Local relation |
|---|---|---|---|
| Lemma 9 exact size identity | Full author manuscript proof and hypotheses reviewed; not independently reconstructed | FOCS 2021; expanded peer-reviewed SIAM J. Comput. version, online 2025 | Exact partial-to-total formula lift; basis/tree/leaf measure only |
| Partial-MFSP ETH lower bound and MFSP consequence | Full statement and cited reduction relationship reviewed; reduction not independently replayed | Underlying Ilango 2020 FOCS paper; journal version SIAM J. Comput. 53(6) | Conditional hardness for full partial truth tables, not sparse pair lists or local excess |
| MFSP search-to-decision | Published theorem statement and full-version construction reviewed; not independently implemented | FOCS 2021 and expanded SIAM J. Comput. paper | Formula-basis result; paper explicitly says it does not relativize |

## Retrieval and citation trail

The source sidecar separates the FOCS proceedings, full manuscript and journal metadata. The 2020 partial-MCSP source record remains the primary source for that ETH hardness theorem; the 2021 paper's Theorems 15–16 are reported as attribution and bridge evidence. Search used the exact title, Lemma 9, “partial-to-total MFSP,” leaf weighting, the DOI, IEEE FOCS proceedings, and the author's full text. No claim is made that partial-MCSP hardness transfers to the repository's bounded-excess model.

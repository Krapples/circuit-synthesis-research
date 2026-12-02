# Ashenhurst 1959 primary-source audit

**Scope and verdict.** This closes the previously open primary-text item for Ashenhurst’s fixed-partition simple disjunctive decomposition theorem. The Berkeley-hosted scan is the original paper, and its OCR-indexed full text exposes the relevant definitions, theorem, and proof. I reviewed the paper’s pages 74–116 by the scan’s printed pagination; the key theorem is on pp. 80–81 (the scan’s PDF pagination and printed pagination differ). Bibliographic details are consistent across the proceedings catalog and independent contemporary/primary citations: the conference met April 2–5, 1957; the paper appeared in 1959 in Part I, vol. 29, pp. 74–116. There is no DOI known.

## Primary source and publication history

Robert L. Ashenhurst, “The Decomposition of Switching Functions,” in *Proceedings of an International Symposium on the Theory of Switching, Part I*, Harvard University Press, Cambridge, Massachusetts, 1959, pp. 74–116, *Annals of the Computation Laboratory of Harvard University*, vol. 29. The symposium was held April 2–5, 1957. The source is [the Berkeley-hosted scan](https://people.eecs.berkeley.edu/~alanmi/publications/other/ashenhurst1959.pdf). No DOI or later author revision is listed in the primary scan. It is a proceedings publication, not a journal article.

The volume number and part labels are muddled in secondary bibliographies: some cite “Part II” or vol. 30. The catalog record identifies the 1959 proceedings as two parts, vols. 29–30; the official NASA NTRS report’s reference 36 and SIAM’s 1959 reference list identify this particular paper as vol. 29, pp. 74–116. I therefore use Part I/vol. 29 and retain the discrepancy as a bibliographic caveat rather than silently combining the inconsistent citations. See [NASA NTRS report, reference 36](https://ntrs.nasa.gov/api/citations/19680027885/downloads/19680027885.pdf#page=148), [SIAM primary article’s references](https://epubs.siam.org/doi/10.1137/0107041), and the [Harvard Annals catalog record](https://ci.nii.ac.jp/ncid/BA12395715?l=ja).

## Definitions and theorem in Ashenhurst

Ashenhurst defines a disjunctive decomposition by partitioning the input variables into disjoint bound and free sets. In the paper’s notation, a simple decomposition has the form

\[
 f(y,z)=F(y,\phi(z)),
\]

where the `y` and `z` sets are disjoint, `F` has the free variables plus one auxiliary Boolean input, and `φ` depends only on the bound variables. The paper explicitly reserves “decomposition” for this disjunctive case after defining more general composite decompositions; see printed p. 78 (scan text lines 176–213; source link above, approximately PDF page 18).

For a fixed `Y/Z` partition, Ashenhurst’s partition matrix has one row per assignment to `Y` and one column per assignment to `Z`; its entries are values of `f`. Its column multiplicity is the number of distinct column vectors (printed pp. 80–81; scan text lines 312–375). Equivalently, these columns are the cofactors `f(y,·)` indexed by assignments to `Y` (depending on which side is named “bound,” this is the orientation transpose of later charts).

**Ashenhurst’s fundamental theorem (printed p. 81).** For the fixed partition, a simple disjunctive decomposition through one Boolean auxiliary function exists if and only if the partition matrix has at most two distinct column vectors. In the source’s proof, multiplicity one is the degenerate constant-auxiliary case; multiplicity two gives two auxiliary classes, and the decoder `F` is constructed row by row. Conversely, if at least three distinct columns occur, the proof selects two nontrivial row vectors that are neither equal nor complementary and derives an inconsistent requirement on `F`; thus no one-bit encoding of the bound side can implement the partition. The theorem and construction/no-go proof appear at scan text lines 378–429, with the formal definition of multiplicity immediately before it. The OCR mangles the inequality glyph in the theorem line; its unambiguous content is “at most two,” as stated by the proof’s exhaustive cases (multiplicity 1 or 2) and the later cited statement in Curtis.

Ashenhurst also proves a matrix multiplicity lemma: if row and column multiplicities are `p` and `q`, then `p ≤ 2^q` and `q ≤ 2^p`; special cases characterize multiplicity 1 and 2 (printed pp. 80–81). The theorem is existential and partition-specific. It does not assert that a partition exists for every nontrivial function, nor that a decomposition minimizes gate count, depth, literal count, or mapped area. The paper cautions in its synthesis discussion (printed p. 78) that decomposition-based synthesis need not yield a minimum network/contact count.

## Relation to Curtis

Curtis’s *A New Approach to the Design of Switching Circuits* (Van Nostrand, 1962), chapter 3, pp. 166–170, restates the fixed-partition criterion and extends the auxiliary interface. If the fixed partition has `r` distinct cofactors on the bound side, `k` Boolean helper functions provide at most `2^k` encodings, and a decomposition through `k` helpers exists exactly when `r ≤ 2^k`, with arbitrary Boolean encoding and decoder functions. Therefore `ceil(log₂ r)` is the minimum number of helper bits for that fixed partition. Ashenhurst is precisely the `k=1` case (and handles the trivial `r=1` case); Curtis supplies the multi-bit form. This statement concerns the information/interface size of the decomposition, not the total number of gates needed to realize helpers and decoder.

The two formulations use chart orientation differently in some later sources: whether rows or columns correspond to assignments of the bound set is a transpose convention. The invariant is the number of distinct cofactors as functions on the free set. This is also why the criterion transfers to the repository’s complete truth-table setting only as a fixed-partition characterization, not as a theorem about its residual-frontier states or edge-excess parameter.

## Local comparison and classification

The repository’s [multi-output/DAG topic document](../papers/multioutput-dag-decomposition.md#ashenhurstcurtis-and-cofactor-classes) states the at-most-two fixed-partition criterion and the `ceil(log₂ r)` generalization. This audit confirms the simple one-helper result directly from Ashenhurst’s proof and confirms that the paper’s scope is disjoint variable partitioning and functional decomposition. Curtis remains the cited source for the multiple-helper extension; it is not newly rederived here beyond the chapter text already reviewed by the repository.

**Correctness:** foundational fixed-partition theorem, directly source-reviewed; no mathematical correction identified. **Publication:** published 1959 proceedings paper; venue metadata resolved with a part/volume citation caveat above. **Novelty relative to this repository:** established classical mathematics, not an original local theorem. **Applicability:** use it to enumerate/validate decomposition interfaces for a selected input partition. It cannot by itself justify a binary-gate lower bound, global optimum, FPT claim in edge excess, or identification of the local distinction-deficit parameter with decomposition-chart multiplicity. To transfer it, one would need a cost analysis of computing `φ` and `F` and an explicit map between the chosen partition’s cofactor count and the local algorithm’s state parameter.

## Source review level

The scan is legally accessible from an institutional Berkeley host. The PDF is large, but its complete OCR-indexed full text is available through the search provider; I read the definitions, partition-matrix lemma, fundamental theorem and proof, synthesis limitation, and introductory historical notes. This is a full-text mathematical review using the scan/OCR, not an abstract-only review. The original visual scan remains the authority if an OCR symbol is ambiguous; here the inequality was resolved from the proof and independent Curtis statement.

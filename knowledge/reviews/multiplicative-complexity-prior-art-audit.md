# Multiplicative-complexity source audit: Schnorr and Boyar–Peralta–Pochuev

**Review date:** 2026-12-01. **Purpose:** resolve what the available primary and follow-on sources establish for two cited results used around the repository's algebraic gate-elimination arguments. The original Schnorr chapter and full Boyar–Peralta–Pochuev (BPP) article were not available as readable full text in this pass; theorem claims below are explicitly attributed to later full-text sources where required.

## Schnorr degree bound

Claus-Peter Schnorr, “The Multiplicative Complexity of Boolean Functions,” in *Applied Algebra, Algebraic Algorithms and Error-Correcting Codes* (AAECC 1988), LNCS 357, pp. 45–58, Springer (1989), DOI `10.1007/3-540-51083-4_47`. The publisher record's abstract defines multiplicative complexity `L(f)` as the minimum number of binary AND (Λ) gates in a circuit over `(AND, XOR, 1)`, and says it relates `L(f)` to the dimension of the dual domain. Full chapter text was not retrieved, so no theorem number/page is assigned to the degree claim in Schnorr's own chapter.

The specific bound used locally is `MC(f) ≥ deg(f) − 1` for Boolean `f:{0,1}^n→{0,1}`, where degree is the ANF degree over `F₂` and cost is the number of AND gates; XOR/affine operations are free. This statement and attribution to Schnorr [Sch88] are repeated in Niels de Vreede's 2020 Eindhoven University dissertation, Chapter 2 §2.1, printed pp. 10–11 (PDF pp. 18–19), and in Sönmez Turan's BFA 2022 paper §1, PDF p. 1. The repository's own degree-at-most-`k+1` induction is a direct proof for shared AND/XOR circuits; the literature attribution is corroborated, not primary-proof reviewed.

## Boyar–Peralta–Pochuev counting result

Joan Boyar, René Peralta, and Denis Pochuev, “On the Multiplicative Complexity of Boolean Functions over the Basis (AND, XOR, 1),” *Theoretical Computer Science* 235(1), 43–57 (17 March 2000), DOI `10.1016/S0304-3975(99)00182-6`. Publisher metadata and abstract were accessible, but the complete journal mathematics were blocked. The abstract defines the measure as minimum AND gates in AND/XOR/NOT circuits, reports a constructive upper bound for even `n`, an existential worst-case lower bound from counting, and a symmetric-function construction.

Meltem Sönmez Turan's “New Bounds on the Multiplicative Complexity of Boolean Functions” (BFA 2022; IACR ePrint 2022/1077, submitted 2022-08-19; NIST full paper released 2022-09-11) gives a full-text account of the BPP counting argument in §3.1 (PDF p. 3): letting λ(n,k) count (n)-variable Boolean functions of multiplicative complexity (k), BPP show

\[
\lambda(n,k)\le 2^{k^2+2k+2kn+n+1}.
\]

The encoding abstraction chooses binary AND operands from the `n` primary inputs, earlier AND outputs, and constant 1; XOR gates are unbounded-fanin/free affine combinations. This is a counting upper bound on the number of functions representable with `k` AND gates, used to infer existence of hard functions. It is not an explicit-function theorem.

Sönmez Turan's Theorem 3.1 (PDF pp. 3–4) refines the count by identifying equivalent AND-input descriptions, including swapped operands and affine/XOR identities; the paper states the improved count saves a factor of `24` per AND gate relative to the BPP enumeration. It thereby strengthens the counting technique, not a local explicit lower bound. The BPP original proof remains unreviewed; the later paper's presentation is the full-text evidence for the formula and mechanism.

## Comparison with repository results

- Degree gives a nonlinear-gate reserve in the free-affine `(AND, XOR, 1)` model. It cannot be added to a separate gate-elimination cost when both charge overlapping AND gates; the local protected-incidence record already flags that double-counting risk.
- Multiplicative complexity can lower-bound total gates after a circuit-model conversion: each `B₂` gate has an implementation using at most one AND and free affine processing, so `MC(f) ≤ C_B₂(f)`. A lower bound on `MC` does not identify which local gates survive a particular elimination ledger.
- Neither result directly concerns complete monotone certificate matrices, local DAG excess `e=B−m+1`, exact synthesis runtime, or the marker-coded PEqualNP SAT language. Any application to a named target needs an explicit semantic and cost-preserving reduction.
- BPP's counting theorem is unlike the repository's target-specific certificate or gate-elimination arguments: it proves many functions require many ANDs but supplies no succinct explicit witness.

## Evidence classification and remaining work

| Source/result | Mathematics | Publication | Novelty/relation |
|---|---|---|---|
| Schnorr 1988/1989 chapter | Abstract/model reviewed; degree bound corroborated in later full texts; original proof not reviewed | Published AAECC proceedings chapter, LNCS 357 | Foundational established result; no new local consequence claimed |
| Boyar–Peralta–Pochuev 2000 | Publisher abstract plus theorem-level later exposition; original proof not reviewed | Peer-reviewed TCS article | Established counting prior art; model is multiplicative complexity |
| Sönmez Turan 2022 | Full mathematical text, especially §3.1 and Theorem 3.1 | BFA 2022 conference paper; IACR ePrint 2022/1077; NIST-hosted paper | Improves BPP count by operand-description deduplication; complementary, not a PEqualNP or total-(B_2) bound |

Searches used author/title/DOI, IACR ePrint, Springer and Elsevier records, NIST repository, and later citation chains. Direct paper text remains the open task for both Schnorr and BPP; no claim of exhaustive retrieval is made. No separately billed APIs were used.

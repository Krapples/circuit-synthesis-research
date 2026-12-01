# Source audit: “2N Circuit Lower Bounds for the Minimum Circuit Size Problem”

**Review date:** 2026-12-01. **Purpose:** trace and critically record a November 2026 manuscript lead found during the bounded distinction-deficit search. This is a full-text mathematical review of a hosted upload, but the author identity and scholarly provenance are unverified. It is not a local Lean build, independent proof reconstruction, or novelty endorsement.

## Source and provenance

The only directly located copy is an [Academia.edu page/upload](https://www.academia.edu/180415409/2N_Circuit_Lower_Bounds_for_the_Minimum_Circuit_Size_Problem), titled “2N Circuit Lower Bounds for the Minimum Circuit Size Problem,” attributed there to **J. A. Wittcop**, dated **November 2026**, marked as a **13-page** manuscript. The webpage exposes the full mathematical text, including definitions, theorem statements, proof sections, formalization claims, and references; that text was reviewed. It also says “version 2” in the paper and includes a November 2026 note.

Searches of the exact title/name and variants, including arXiv, ECCC, DBLP, DOI/proceedings, and author/institutional-repository terms, returned no author-hosted copy or independent bibliographic record. No citation chain beyond the manuscript's own references was identified. Thus the Academia page is the only located source, its uploader/author relationship is not established here, and publication status is **unverified manuscript / no refereed venue located**. No stable scholarly identifier exists in the evidence found; the Academia page ID is only a host URL. Do not silently cite it as a published or author-verified theorem.

## Theorem-level content in the hosted text

The paper defines `N=2^n` and the total Boolean function `MCSP[s]` on `N` table bits: an input is accepted iff it is the truth table of an `n`-input function having a circuit with at most `s` gates. Its circuit model is a topologically ordered DAG with **all 16 binary Boolean operations**; sources may be constants, input literals or negated literals, or earlier gate outputs or their negations. Only binary gates are charged. This free literal-negation convention is within one gate of usual `B₂` size, and the manuscript states that its `MCSP[n−1]` accepted tables agree with the usual convention for `n≥3`.

**Theorem 1.1 as stated in the upload:** for `n≥3`, `N=2^n`, and
`K=floor(log₂ |MCSP[n−1]^{-1}(1)|)`,

`C(MCSP[n−1]) ≥ 2N − ((9n−3)N)/(n+1)^2 − 2n − 2K − 6`,

with a circuit-counting estimate `K=O(n log n)`. Consequently the bound is `(2−o(1))N`. The page text supplies the explicit estimate
`K ≤ (n−1)(9+2 log₂ n)+log₂(5n²)` and explains the finite ranges where the bound becomes positive. The source calls this a Schnorr-type lower bound and says it is below the best linear lower bounds for other explicit functions when measured against the `N` input bits of `MCSP`.

The proof's model-specific idea is a recursive gate-elimination game over subsets `F` of table positions. Restrict all positions outside `F` to zero; each state remains a threshold test on sub-tables. General gate elimination says fixing a variable read by `d` gates saves at least `d` gates; if a read gate becomes constant and has a reader, two gates can be removed. A one-gate step has a constrained XOR-type or OR-type cofactor pattern. At threshold `n−1`, tables of one point, nearby two-point tables, and three-point “corner” tables yield the required local structure. XOR-type exceptional steps can occur only when `|F|≤2n`; OR-type exceptional steps create event points with at most `2n−1` nearby positions at Hamming distance one or two. A potential argument bounds pair counts among event points, and Hoffman’s spectral inequality for the distance-1-or-2 Cayley graph bounds their number by `(9n−3)N/(n+1)^2`. Each other elimination step saves two gates, yielding the displayed lower bound. The extracted text gives the argument in Sections 2–8, especially Lemmas 2.1–2.3, 3.1, 4.2–4.5, 5.1, 6.1, 7.1 and Theorem 1.1.

The upload also states two extensions, which need additional hypotheses/evidence:

- **Threshold `n+1`, Theorem 9.4:** for `n≥5`, assumes `C(EQ₅)≥7`, where the all-equal five-variable lower bound is reported from exhaustive computation without a checked certificate. It claims `C(MCSP[n+1])≥2N−(16+o(1))N/n`. The finite Lean theorem retains `C(EQ₅)≥7` as a hypothesis; the asymptotic estimate and some counting claims are listed as not formalized.
- **Threshold `n`, Theorem 10.2:** for `n≥4`, assumes `C(EQ₄)≥5`, also reported by an un-certified exhaustive computation. It claims `(3/2−O(1/n))N`. The proof's odd-radius-3 Hoffman estimate loses a factor relative to the threshold `n−1` result. The Lean result includes explicit spectral ratios, but the computation of `C(EQ₄)` is not machine-certified in the source.

The text claims the `MCSP[n−1]` theorem is machine-checked in Lean 4/Mathlib with no unproved inputs; it names theorem `d1a` and says no cited assumptions are used. It claims standard axioms only for the conditional `n+1` and `n` statements. The Lean files and enumeration materials are said to be attached to the PDF, but neither archive was independently retrieved, built, or axiom-audited in this task. These remain **author/source-reported formalization claims**, not reproduced verification.

## Published baseline and significance if correct

Chen, Li and Yang's published CCC 2022 paper, “Extremely Efficient Constructions of Hash Functions, with Applications to Hardness Magnification and PRFs” (LIPIcs 223, Article 23; ECCC TR22-086), defines `MCSP[s(n)]` on a truth table of length `N=2^n` and explicitly says that proving an unconditional `2n−o(n)` circuit lower bound for MCSP, even against deterministic circuits, was open (ECCC text, p. 8 / PDF lines 195–200; [ECCC report](https://eccc.weizmann.ac.il/report/2022/086/), [CCC 2022 proceedings](https://doi.org/10.4230/LIPIcs.CCC.2022.23)). Here the literature paper's `n` in “2n−o(n)” denotes the input-length parameter of the language; the manuscript uses `N` for the truth-table input length, so its claimed `2N−o(N)` threshold result is aligned in scale with that open target. The cited open problem predates the upload; it does not contradict a later result.

If the hosted Theorem 1.1 is correct and its full-basis model/definition matches that baseline, it would be important progress on an explicit MCSP lower bound. However, that significance increases the need for source provenance and independent scrutiny: the claim currently rests on one host-uploaded manuscript, with no author-controlled version, independent bibliographic record, retrieved Lean archive, or reproduced proof. Record it as **potentially important unrefereed prior art**, correctness **source-text reviewed but independently unverified**, publication **unverified**, and novelty **unresolved**. Do not update established lower-bound frontiers until authorship, proof, and formalization can be checked.

## Comparison with repository research

This source is unusually relevant to **explicit lower bounds and gate elimination**: it applies a recursive restriction method to the explicit Boolean function `MCSP[n−1]` itself, using sparse exceptional one-gate steps and spectral counting. It is not an algorithm for finding minimum circuits for an input truth table. The external function being lower-bounded has `N=2^n` input variables (one per truth-table position); its `(2−o(1))N` bound is about the complexity of this meta-computational predicate.

It does **not** subsume the repository's certificate-intersection rank theorem, guarded rank-tight family, low-excess synthesis algorithm, or distinction-deficit frontier algorithm. The local excess parameter `e=B−m+1` is measured on an unknown candidate circuit computing a supplied `m`-variable target (and its FPT claim seeks a fixed truth-table-length exponent). Here `MCSP[n−1]` is a specific function on `2^n` external input bits and the result is a lower bound in the unrestricted full binary basis. No parameter-preserving reduction between these objects is given. It also does not establish the repository's PEqualNP/SAT-string theorem: a language/function reduction with exact table encoding, gate basis, output length and size overhead would be needed.

The method may be worth comparing against local recursive elimination: both reason about essential variables, cofactors, cost drops under restrictions, and exceptional one-gate steps. The manuscript's two-/three-point table lemmas and Hamming-distance spectral graph are specific to the `MCSP[n−1]` threshold predicate and its chosen zero-restriction game. They do not give a generic per-input saving or a local `fix_many` theorem. Its result should be added as **potentially important, unrefereed external prior art** for the explicit-lower-bound topic, while mathematical correctness remains source-reviewed rather than independently verified and local novelty remains unresolved.

## Search/review record and limitations

Queries used the exact title, author string, `MCSP[n−1]`, author-home/institutional terms, and arXiv/ECCC/DBLP/proceedings filters. Only the Academia.edu upload surfaced for this title. Full mathematical text was reviewed through the page's extracted 13-page document; no separate legally retainable local copy was made. The page is readable, but the uploader's authority, manuscript history, code archive, and whether the displayed text is the author's intended final version remain open. Search non-hits are not evidence of originality.

**Classification:**

- Mathematical statement: precise theorem and proof argument reviewed in a single hosted manuscript; not independently reconstructed.
- Publication: unrefereed manuscript status reported by the page; no independent venue/version registry found.
- Formalization: `MCSP[n−1]` Lean proof claimed by source; not built/replayed, and code archive unavailable in this audit.
- Novelty: possible prior art on unrestricted circuit lower bounds for the explicit `MCSP[n−1]` predicate; not a subsumption of repository excess-FPT or certificate-rank results absent a reduction.

Next steps if a provenance lead appears: verify authorship and version with an author-controlled repository; retrieve and pin the Lean source archive; inspect exact theorem statements and axiom closure; independently check the gate-elimination and Hoffman steps; search later corrections or referee correspondence.

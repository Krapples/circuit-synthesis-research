# Review: Yianni–Allahyar binary-encoded 3-SAT circuit bound

**Review status (2026-12-01).** Full mathematical text reviewed: arXiv v1, §§1–8.2 (definitions, restrictions, degree argument, weighted elimination, composition, finite/asymptotic theorem), with linked Lean source archive inspected at declaration level. This is a source review, not an independent proof audit: I did not build the Lean archive or re-prove its long elimination/accounting lemmas. No independent Lean verification is claimed. Publication venue/status: arXiv preprint v1; no proceedings or journal venue identified in the sources checked. Novelty is assessed as a potentially new encoding-specific SAT-function lower bound, not an established or independently confirmed prior-art claim.

## Source and version

Theodoros Yianni and Sahibzada Allahyar, “A $(17/7-o(1))n$ Circuit Lower Bound for Binary-Encoded 3-SAT,” arXiv:2611.30887v1, submitted 23 Nov 2026, 23 pages, [arXiv record](https://arxiv.org/abs/2611.30887), [full text](https://arxiv.org/html/2611.30887), DOI listed by arXiv: `10.48550/arXiv.2611.30887` (DataCite registration pending at retrieval). ArXiv identifies the subject as cs.CC and math.CO; no venue listed. A prior/public deposit is Yianni–Allahyar, “The first lower bound improvement on the unrestricted circuit complexity of 3-SAT. A step towards P ≠ NP,” Zenodo v5, posted 3 Nov 2026, DOI [10.5281/zenodo.23925452](https://doi.org/10.5281/zenodo.23925452), CC-BY 4.0. The 17/7 Lean zip downloaded from that record matched its MD5 `326fc5ea83462bcf8c5e4fab25780e1c`; its README states Lean 4.35.0 and pins Mathlib. The archive README cites manuscript SHA-256 `3add7ce069dafc22cd13cfc923d596edf43693098a8b67e7a25ede4b82fbcf63`; exact identity of that archived manuscript to every line in arXiv v1 is not established here. The arXiv v1 references Zenodo v5 as the formalization source.

## Exact function and theorem

For each integer `w ≥ 5`, let `m=2^w−1`; the input is exactly `n=3m(w+1)` bits, grouped as `m` ordered clauses, each containing three literal fields. A field has a `w`-bit little-endian identifier and one sign bit. IDs `1,…,m` name variables; ID 0 is invalid. The total function `F_w:{0,1}^n→{0,1}` rejects every string with an invalid ID and otherwise returns satisfiability. Unused variables, repeated literals/clauses and tautologies are allowed (arXiv §2, Definition 2.1; Lean `SatLowerBound/Encoding.lean`, `inputBits`, `satFunction`, `invalid_eq_false`).

The circuit model `B₂` is a finite acyclic network with a designated output. A gate is any Boolean function of at most two predecessor values; repeated predecessor use is allowed. Unary and constant gates count one, inputs/wires count zero; depth, sharing and nonuniform choice by input length are unrestricted (arXiv §2, Definition 2.2). The arXiv Theorem 1.1 (§1) states, only along `n=3(2^w−1)(w+1)` as `w→∞`,

`C_B₂(F_w) ≥ (17/7)n − O(n log log n / log n)`,

with a weighted-modular alternative `≥ (17/7)n − O(n/√log n)`. The more precise finite Theorem 8.2 (§8) states for integers `4≤r≤w−1`, `3≤k≤r−2`, and `2^(k−2)>log₂(6r(r−1))+r log₂3`,

`C_B₂(F_w) ≥ n + ceil(((30r−42(k+1))(m−2^r)−3)/7)`.

There is no theorem here for every input length, the repository’s `PEqualNP.Search.SAT` language, a superlinear bound, or P≠NP. The authors explicitly say the result is linear and does not settle P versus NP (Zenodo description; arXiv title/abstract and §9).

## Argument and assumptions that matter

1. **Embedding via a restriction (arXiv §§3–4).** The restriction uses negative triple-repeated clauses to force selected variables false; the surviving clauses are positive. In each free literal-ID field, the low `r` bits feed a Boolean test `g`. This makes the restricted SAT function a read-once composition over disjoint identifier blocks, while fixing most description bits. Lemma 4.6 transfers a lower bound on the restricted function and adds one eliminated gate per fixed essential description bit. Lemma 3.2 proves every original description bit essential. These are the parts that pay for measuring against the *full description length*.
2. **Robust, full-degree test functions (arXiv §5).** The counting construction (Proposition 5.9) and the weighted modular construction (Proposition 5.10) provide tests with full algebraic degree and persistence of pairwise distinction after restrictions. In the latter, weights `1,…,r` are summed mod the least prime `p>2r`; Balandraud’s subset-sum theorem supplies robustness at `k=O(√r)`. The first construction gives `k=log₂r+O(1)` under the theorem’s explicit counting inequality. These are proof ingredients, not a claim that SAT itself has a modular structure.
3. **Degree contribution (arXiv §5, Proposition 5.5).** For a function of full algebraic degree `L` over `F₂`, at least `L−1` nonlinear gates are required in the full binary basis. The paper cites Schnorr (1989) for this multiplicative-complexity fact. This is combined with the elimination potential, not substituted for it.
4. **Weighted elimination (arXiv §§6–7, Lemma 7.1).** Gates are classed as parity (`XOR`/negated XOR) or nonlinear. The potential charges 7 per parity gate and 4 per nonlinear gate, less up to two credits per input based on unique-successor configurations. For functions satisfying the paper’s `E1/E2` dependence and `S4` pair-cofactor hypotheses, restriction of a suitably selected input reduces the potential by at least 14. This is a specialized, extensive case analysis with circuit normalization, propagation, fan-out accounting and safeguards against double charging. Robustness supplies the hypotheses for read-once compositions until each block reaches `k+1` free bits (Theorem 8.1). Full degree contributes the extra `3(L−1)` units, yielding `C_B₂(G) ≥ ceil((17L−14(k+1)B−3)/7)` for `B` disjoint restricted blocks and `L` total free bits. The exact function hypotheses and stopping threshold are essential; the coefficient does not follow from a generic gate-elimination lemma.
5. **Sparse asymptotics (arXiv §8, Theorem 8.2).** Choosing `r=w−ceil(log₂w)−1` retains `n−O(n log log n/log n)` free description bits and `k=log₂r+O(1)`. The modular variant uses `k=O(√r)` and gives the alternative error. The bounds are on a sparse subsequence of lengths due to `m=2^w−1` and the exact fixed-length encoding.

**Limits/technical review.** The theorem and its assumptions are explicit in the full text. I read the sections containing the construction, elimination, composition and finite theorem, but did not independently validate every case of Lemma 7.1 or every formalization proof. Treat correctness beyond the source-level proof as **paper-proved / source-formalized, independently unaudited here**. The construction’s algorithmic cost for choosing the weighted prime/residue is analyzed in the paper’s stated sequential Boolean-list/unary-counter model; it is not an assertion about Lean runtime. The authors’ result concerns circuit *size* only, with no depth or uniformity bound.

## Lean archive inspection

The Zenodo archive was downloaded and checksum matched; its README says Lean 4.35.0, pinned Mathlib revision, `lake build Credit`, and an axiom audit limited to `propext`, `Classical.choice`, `Quot.sound`, rejecting custom axioms/`sorryAx`. I inspected `Credit/TwoLevel/ManuscriptTheorem.lean`, `WeightedGraphBound.lean`, `ManuscriptConditions.lean`, `NetworkSemantics.lean`, `AuditBasic.lean`, plus the older `SatLowerBound/Encoding.lean` definitions. The declarations `paper_finite_ceiling_bound_graph_equations` and `paper_logarithmic_bound_graph_equations` explicitly lift the ordered circuit results to arbitrary labelled acyclic networks with arbitrary sharing; `paper_weighted_log_bound_graph_equations` gives the weighted asymptotic variant. `NetworkSemantics` derives an ordered topological representation and its evaluation correspondence. `PaperE1`/`PaperE2` state the manuscript dependence conditions; comments explicitly distinguish these from internal conditions allowing unused ambient coordinates, and `paper_elimination_E2` states the conversion boundary. The package audit source checks the theorem type and axiom dependencies, but I did not execute it. A text scan found no `sorry` or `admit` in the reviewed theorem sources, which is not a substitute for a full transitive build/audit.

The source archive contains a `SatLowerBound/` tree as well as the `Credit/TwoLevel/` theorem development; the README’s stated final theorem paths are under `Credit/TwoLevel/`. I treated the latter as the target rather than inferring that every parallel/older module is part of the final proof. Package source reviewed; build status in this review: **not run**.

## Prior art and comparison

### External results

The paper itself places this result among explicit-function linear lower bounds. Schnorr (1974), Stockmeyer and Paul (1977), Blum (1984), Find–Golovnev–Hirsch–Kulikov (2023), Li–Yang (STOC 2022), and Mishra–Santhanam (ECCC TR26-260, rev. 1, 3 Nov 2026) give larger constants for other explicit functions/models as cited in arXiv §1, refs. [2]–[8]. In particular, 17/7 is **not** the record coefficient for arbitrary explicit functions; the claimed contribution is an encoding-specific lower bound for a 3-SAT decision function where only the elementary `n−1` bound was previously identified by the authors. Lachish–Raz use strong two-dependence with a basis excluding parity; Kojevnikov–Kulikov (CiE 2010, §3; DOI `10.1007/978-3-642-13962-8_27`) combine weighted gate elimination and full-degree nonlinear-gate bounds. The present proof’s high-level ingredients and coefficient logic therefore have direct methodological predecessors; the claimed new part is their stronger, two-credit elimination/accounting coupled to the identifier embedding and resulting target-specific finite bound. No earlier exact equivalent theorem for this specified `F_w` encoding was found in the search pass, but that negative search is not a novelty proof.

### Repository SAT results and non-transfer

The checked local record [NOTES_SAT_ENCODING_BOUNDS.md](../../sat-search/NOTES_SAT_ENCODING_BOUNDS.md:1) concerns another total language and model: `PEqualNP.Search.SAT = {x | ∃φ, encodeCNF φ=x ∧ Satisfiable φ}` with marker-coded variable-length CNF strings; its local bounds use free-NOT fan-in-two AND gates (AIG count), plus a model transfer to an external counted AND/OR/NOT circuit. The record reports a 17/12-type bound on all even lengths in that encoding and an end-to-end `4n/3−3` theorem for lengths `6Q`, as well as a robust-identifier `2n−o(n)` result on multiples of six. A direct fixed-width-to-marker-code map is constructed below. It preserves the semantic function with linear overhead, but the gate models and input lengths still differ, so the 17/7 coefficient cannot be compared directly with the local AIG/AND-OR-NOT coefficients.

### Controlled reduction to PEqualNP string lengths

There is a simple encoding map from the paper's `F_w` inputs to the repository's serialized CNFs. Let `m=2^w−1` and let the paper input length be `n=3m(w+1)`. Each of its `3m` literal fields contains a `w`-bit identifier `u` and a sign bit. For each identifier, replace it by `u+2^w`; this has exactly `w+1` significant bits, even when the source identifier contains trailing zeroes. Encode the sign and those bits using the repository's marker code, then retain the paper's three literals per clause.

Let `z` indicate whether any source identifier is zero. If `z=0`, the translated formula is satisfiable exactly when the original formula is, because `u↦u+2^w` is an injective variable renaming. If `z=1`, override the first two clauses by `(x∨x∨x)` and `(¬x∨¬x∨¬x)` for the same fixed variable `x=2^w+1`; this is unsatisfiable and matches `F_w`'s invalid-identifier output 0. This construction uses `m≥31`, so the two clauses exist.

Every output literal has `w+1` identifier bits, so the serialized word has a fixed length

`N_w = m(6w+20) = 2n+14m`.

The map has a `B₂` circuit of size at most `3mw−1+6(w+2)`: compute each of the `3m` zero-ID flags in `w−1` binary gates, OR the flags using `3m−1` gates, then use at most one two-input gate per output bit in the six overridden literal fields. All other output bits are copied or constant. Hence

`C_B₂(F_w) ≤ C_B₂(PEqualNP.SAT_{N_w}) + 3mw−1 + 6(w+2)`.

Combining this with the paper's theorem gives, along this sparse sequence,

`C_B₂(PEqualNP.SAT_{N_w}) ≥ (10/7)n − o(n) = (5/7)N_w − o(N_w)`,

since `3mw=n−3m`, `m=o(n)`, and `N_w=2n+14m`. This is a paper-level reduction argument in this review, not a Lean-checked repository theorem. It establishes a real one-way transfer and updates the previous “no reduction established” finding.

**Effect on local results.** The transfer is in a stronger full-binary-basis `B₂` measure but only yields about `(5/7)N_w` gates and only at the mapped lengths. The repository's larger `4N/3−3` results are for its free-NOT/AIG or counted AND/OR/NOT models; those coefficients cannot be compared to `B₂` without a proved basis conversion. No contradiction follows. This supplies a potential application of the external theorem to the local language, but it does not improve the strongest local lower bounds after model conversion is taken into account, and it does not establish a bound at every length.

### Classifications

- Mathematical correctness: **paper-proved; Lean source package supplied and statement-level inspected; independent proof/build audit open**.
- Publication: **arXiv v1 / Zenodo preprint; no peer-reviewed venue identified**.
- Novelty: **potentially new target-specific application/extension**, with weighted elimination and degree ingredients established prior art; exact-equivalence search incomplete and originality unconfirmed.
- Repository relation: a controlled reduction now transfers the `F_w` lower bound to PEqualNP at the sequence `N_w=2n+14m`, with `B₂` bound `(5/7-o(1))N_w`; the local AIG/AND-OR-NOT bounds remain model-incomparable absent conversion, and the reduction does not establish all-length bounds.

## Actionable directions for our research

1. Record the exact encoding as a separate benchmark target before making any comparison. A useful theorem would explicitly translate the paper’s fixed-width formula words to/from `PEqualNP.Search.SAT` with input-length control and a circuit overhead theorem; absent that, slope comparisons are misleading.
2. Inspect the archive’s complete axiom audit and reproduce `lake build Credit` in a clean pinned Lean environment if independent verification is desired; review the exact graph-equation-to-ordered compilation and the two-credit accounting lemmas first.
3. Reuse the paper’s formal distinction between full-support `PaperE1/E2` and internal conditions with unused ambient coordinates when auditing our own robust elimination arguments. Compare the potential/credit invariant with `Robust.lean` and block-product lemmas, retaining model assumptions explicitly.
4. For novelty follow-up, check later versions/citations and the exact cited 2026 ECCC manuscript. Current arXiv v1 provides no forward-citation chain, and search results do not establish exhaustive prior-art absence.

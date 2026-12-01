# Critical mathematical audit: hosted MCSP lower-bound manuscript

**Reviewer:** Luna (independent source consistency review)
**Review date:** 2026-12-01
**Scope:** Theorem 1.1 and its dependencies in the hosted 13-page text. This is a consistency check of the displayed argument, not an independent proof reconstruction or Lean verification.

## Source and review status

Reviewed the full mathematical text exposed by the [Academia.edu upload](https://www.academia.edu/180415409/2N_Circuit_Lower_Bounds_for_the_Minimum_Circuit_Size_Problem), including Sections 2–8, Theorem 1.1, and the later-threshold claims relevant to the stated model. The page attributes the November 2026, version 2 manuscript to J. A. Wittcop. Authorship, version history, and publication venue remain unverified; no author-controlled repository or independent publication record was located in the companion source audit. The page reports a Lean 4/Mathlib formalization named `d1a`, but its attachment was not retrieved or built. Therefore every claim below is based on visible source text only.

## Theorem and circuit model checked

Put `N=2^n`. The input bits of `MCSP[s]` are the truth-table positions of an `n`-input Boolean function; acceptance means that the function has a circuit of at most `s` gates. The manuscript counts binary gates in a topologically ordered DAG, permits any of the 16 binary Boolean operations, and permits constants, signed input literals, and signed prior gate outputs as sources. Negated wires/literals are free; only binary gates are charged. This is a specific full-binary-basis convention and must be kept distinct from other bases or gate-count conventions.

Theorem 1.1 states, for `n≥3`, `K=floor(log₂ |MCSP[n−1]⁻¹(1)|)`,

`C(MCSP[n−1]) ≥ 2N − ((9n−3)N)/(n+1)^2 − 2n − 2K − 6`,

and bounds `K=O(n log n)`, yielding `(2−o(1))N`. The count in the text is `K ≤ (n−1)(9+2 log₂ n)+log₂(5n²)`.

## Internal consistency findings

I found no apparent algebraic or counting contradiction in the displayed chain proving Theorem 1.1. The main steps check as follows.

1. **Gate elimination (Lemma 2.1).** Under the stated fan-in-two model, fixing an input read by `d` gates makes each such gate a unary function of its other source, so it can be replaced by a constant, wire, or negated wire and removed. The claimed `d`-gate saving is consistent. If a replaced gate becomes constant and has a reader, removing that gate and one reader gives the stated two-gate saving. The minimum-circuit exclusions for duplicated or inessential sources are also consistent with deletion/substitution.

2. **Excess/equality structure (Lemma 2.2).** In the output cone of an `s`-gate circuit, at least `s−1` gate-output source slots must feed later gates, and at least `ess(f)` slots must read essential variables. Thus `2s ≥ s−1+ess(f)` and `s≥ess(f)−1`. In the equality case there is no slot slack: the first gate reads two distinct essential variables and no later gate reads either. This is the structural fact used in the local restriction argument.

3. **One-step lemma (Lemma 3.1).** Starting with a minimum circuit for a function with at least three essential inputs, the first gate must be non-unary on two distinct essential inputs. If one input is read elsewhere, fixing it removes at least two gates. Otherwise it is read only by the first gate. The source's division into XOR-type and AND-with-one-odd-corner cases is exhaustive for a genuinely binary Boolean operation up to input/output polarity. The chosen restrictions give either a two-gate drop or the stated one-gate XOR/OR cofactor pattern. This is consistent on inspection.

4. **Small tables and corner counting (Lemmas 4.1–4.5).** The one-point and distance-at-most-two two-point upper constructions have the stated costs. The induction for the lower bound uses the equality case above; its involution argument rules out an XOR first gate for the specified two-/three-point configurations, and the AND case either forces a forbidden corner or reduces to one fewer variable. The corner-completion count is at most two choices for a distance-two pair and `2(n−1)` for a distance-one pair. These arguments appear internally consistent, although I did not reconstruct every induction case as a stand-alone proof.

5. **Exceptional steps and potential (Lemmas 5.1–6.1).** For an XOR-type pair, the singleton/pair/triple acceptance facts force each other free position to complete a corner, so `|F|≤2n`. For an OR-type event point, every nearby free point must complete a corner with the distinguished pair, leaving at most `2n−1` nearby positions. In the recursive inequality, a two-gate drop pays for the lost two units of `2|F|`; an XOR one-gate step is paid by the `min(|F|,2n)` term; an OR one-gate step adds the event point to `P`, and its ordered-pair count rises by at most `2(2n−1)`. The additive base slack `2(K+3)` covers `|F|≤K+3`.

6. **Hoffman arithmetic (Lemma 7.1).** The distance-1-or-2 cube graph has degree `D=n(n+1)/2`. A weight-`w` character has eigenvalue
   `t+(t²−n)/2 = ((t+1)²−(n+1))/2`, for `t=n−2w`, hence every eigenvalue is at least `−(n+1)/2`. Parseval gives the stated induced ordered-edge lower bound. Substituting `pc(P)≤2(2n−1)|P|` yields
   `α(n+1)²/2 ≤ 4n−2+(n+1)/2=(9n−3)/2`,
   so `|P|≤(9n−3)N/(n+1)²`. The lower eigenvalue need not be attained for every parity of `n`; the proof only needs it as a valid lower bound.

7. **Final substitution and asymptotic.** Lemma 6.1 at the full set of `N` positions gives `2N≤C(MCSP[n−1])+|P|+2n+2K+6`; the Hoffman estimate gives the displayed theorem. The printed inequality `(9n−3)n≤9(n+1)²` holds. The circuit count overcounts circuits of size at most `n−1` by using at most `n` choices of size, at most `16(5n)²` gate-operation/source choices per gate, and at most `5n` outputs; its logarithm gives the stated `O(n log n)`. Since `n log n=o(2^n/n)`, the error terms imply `(2−o(1))N`.

## Gaps and limits of this audit

- **The proof is not independently verified.** The source text asserts Lean checking, but the attached Lean archive and its exact imports/axioms were unavailable in this review. In particular, I cannot confirm that `d1a` matches the displayed theorem, that the attachment is complete, or that no hypotheses are hidden in imported declarations.
- **The source's short reductions are not all expanded into formal detail.** The gate-elimination and two-/three-point induction arguments look consistent, but this audit does not supply a replacement proof for the Boolean-operation case split or every induction branch.
- **Convention alignment remains a theorem-level obligation for comparison.** The result concerns arbitrary binary Boolean gates with free signed wires and constants. It cannot be transferred to a basis with charged NOT gates, restricted gate types, fan-out restrictions, formulas, or other size conventions without an explicit reduction and size accounting. The manuscript asserts its `MCSP[n−1]` accepted set agrees with the usual convention for `n≥3`; that convention-matching claim was not separately reconstructed here.
- **Later thresholds have explicit unverified premises.** The `n+1` result assumes `C(EQ₅)≥7`, and the `n` result assumes `C(EQ₄)≥5`. The manuscript reports exhaustive computations but says no certificate was checked. These do not affect Theorem 1.1, whose displayed argument does not use those premises.
- **No error found is not a correctness certification.** The conclusion is limited to visible-text consistency and arithmetic; deep proof validity remains open pending the formal artifact or independent reconstruction.

## Prior-art comparison

Chen, Li, and Yang's published CCC 2022 paper (ECCC TR22-086) states that an unconditional `2n−o(n)` circuit-size lower bound for MCSP, even for deterministic circuits, remained open at that time ([ECCC report, revision 1](https://eccc.weizmann.ac.il/report/2022/086/revision/1/download/#page=8); [CCC proceedings DOI](https://doi.org/10.4230/LIPIcs.CCC.2022.23)). Their `n` is the truth-table function's input parameter, while the present manuscript uses `N=2^n` for MCSP's input length. The claimed `(2−o(1))N` result is aligned in scale with that historical open target if its model matches. The earlier paper neither implies nor contradicts a November 2026 claim. Search results for MCSP lower bounds surfaced substantial results for restricted models (including formulas and branching programs), but none located in this bounded check implies or contradicts the unrestricted full-binary-circuit statement at threshold `n−1`.

## Verdict and next check

**Source consistency:** no concrete arithmetic or internal counting error identified in Theorem 1.1's visible proof.
**Mathematical correctness:** open; source-text reviewed, not independently proven or machine-verified here.
**Publication status:** unverified hosted manuscript; no refereed venue confirmed.
**Novelty:** unresolved; the 2022 published source supplies a historical open-problem baseline, not an originality proof.
**Repository impact:** potentially important explicit-lower-bound prior art if authenticated and verified; no parameter-preserving reduction is supplied to the repository's certificate-intersection rank theorem, distinction-deficit FPT, or low-excess synthesis results.

Highest-value follow-up is obtaining the author-linked Lean archive and checking the exact `d1a` theorem statement, dependency closure, and axioms, then independently verifying the gate-elimination and small-table lemmas. Keep this item out of established-frontier summaries until that review is complete.

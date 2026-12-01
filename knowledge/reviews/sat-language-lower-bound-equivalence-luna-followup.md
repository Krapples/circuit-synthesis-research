# Luna follow-up: reductions between SAT-string and circuit-complexity functions

**Review date:** 2026-12-01. **Scope:** a bounded prior-art audit of circuit-complexity-preserving reductions, MCSP encoding reductions, and whether ordinary NP-language reductions transfer lower bounds to the repository's exact serialized SAT function. This is not a proof check of the local Lean bridge, and a bounded search non-hit is not an originality claim.

## Target function and existing local comparison

The repository target is the fixed-length total Boolean function obtained by evaluating membership in `PEqualNP.Search.SAT` on every bit string of length `N`, with the repository's marker-coded variable-length CNF serialization. The relevant fixed-length functions are not the same object as the Fw family in Yianni–Allahyar: Fw has exactly `3m` fixed-width literal fields for `m=2^w−1` clauses, rejects ID 0, permits unused variables/repetitions/tautologies, and is measured in full two-input Boolean basis B₂ with unary/constants charged. The local target has its own parser/grammar, complete-string semantics, and counted AND/OR/NOT (or free-NOT AIG after a one-way transfer) cost conventions. These distinctions are set out in the full-text [binary-encoded 3-SAT review](../papers/binary-encoded-3sat.md) and local [SAT-string proof audit](pequalnp-local-sat-string-proof-audit.md).

The repository already contains a paper-level map from Fw inputs to marker strings at lengths
`N_w = m(6w+20) = 2n+14m`, where `n=3m(w+1)`. It adds `u↦u+2^w` to each fixed-width ID; invalid-ID flags detect source ID 0 and force a contradictory pair of clauses. The recorded B₂ map cost is at most `3mw−1+6(w+2) = n+O(w)`. Thus the current record derives

`C_B₂(Fw) ≤ C_B₂(SAT_Nw) + n + O(w)`,

and from the published/source-reviewed Fw bound obtains `C_B₂(SAT_Nw) ≥ (5/7)N_w−o(N_w)` on this sparse sequence. Counted AND/OR/NOT circuits are a subset of B₂ circuits, so that same lower bound transfers to the counted model. The reduction and arithmetic are **paper-level and independently not formalized here**; this follow-up treats them as the existing repository claim under audit, not as newly Lean-verified evidence.

## What circuit-complexity reductions actually preserve

Let `R_n : {0,1}^n → {0,1}^{M(n)}` and suppose `f_n(x)=g_{M(n)}(R_n(x))`. In a shared fan-out B₂ model, circuit composition gives

`C_B₂(f_n) ≤ C_B₂(g_{M(n)}) + C_B₂(R_n)`.

Therefore `C_B₂(g_{M(n)}) ≥ C_B₂(f_n)−C_B₂(R_n)`. This elementary simulation is the relevant transfer rule: a polynomial-time many-one reduction only gives a polynomial-size circuit for `R_n` in general, which may swamp a linear lower bound. A reduction adequate for a linear lower bound must state its exact output length, semantics on **every** source string, and a circuit implementation whose gate count is below the lower-bound margin. If the source and target gate bases differ, include a costed simulation factor/additive term.

The foundational projection notion is tighter. Valiant defines a projection by substituting each source function's variable with a target variable or a constant; for Boolean projections his allowed substitutions also include complemented target variables (1982 full text, printed pp. 254–256). A literal/constant projection is essentially wire relabelling. In a basis with free input phases it preserves size; with charged NOT gates, the negative input substitutions can be implemented by at most one NOT per distinct target input (at most `n` extra gates). Projection reductions therefore often transfer circuit lower bounds cleanly, but the local SAT serialization map has conditional invalid-ID repair and is not a projection. Its explicit O(n) implementation cost matters and subtracts a full linear term.

This comparison yields a useful audit rule for future encodings:

1. Write the source and target as total functions on exact fixed lengths, including malformed inputs.
2. Orient the equality as `f = g∘R`; the lower bound for `f` then gives a lower bound for `g` only after subtracting the circuit size of `R`.
3. Bound `C(R)` in the same basis/cost convention and account for target-length growth `M(n)`.
4. Keep sparse-length transfer separate from all-length claims.

## MCSP reductions are a different question

Cody D. Murray and R. Ryan Williams, “On the (Non) NP-Hardness of Computing Circuit Complexity,” *Theory of Computing* 13(4), Article 4, pp. 1–22 (2017), DOI [10.4086/toc.2017.v013a004](https://doi.org/10.4086/toc.2017.v013a004); preliminary version at CCC 2015, LIPIcs 33, pp. 365–380, DOI [10.4230/LIPIcs.CCC.2015.365](https://doi.org/10.4230/LIPIcs.CCC.2015.365). The relevant CCC full-text sections and appendix were reviewed; publication metadata was checked against the final ToC record and the existing repository paper review.

Their MCSP instance is a truth table `T` of length `2^ℓ` and a size threshold `k`; for concreteness they use fan-in-at-most-two AND/OR/NOT circuits (CCC §1, p. 366). Theorem 1.2 says that for every `δ<1/2`, no `TIME(n^δ)` reduction maps PARITY to MCSP (CCC p. 368). They also show that polynomial-time NP-hardness of MCSP would imply `EXP ≠ NP∩P/poly` and hence `EXP ≠ ZPP` (Theorem 1.3, p. 368); this is a conditional barrier result, not a theorem saying MCSP is easy or not NP-hard under unrestricted reductions. Appendix A, Proposition 4, proves `TIME(poly(log n))` reductions between their unary and binary encodings of the truth-table/threshold pair (pp. 380–381). The construction changes representation of MCSP instances while preserving the MCSP yes/no predicate.

These statements do **not** give a circuit-size reduction between the local SAT membership function and MCSP, nor a reduction from Fw to PEqualNP's serialized SAT with `o(n)` gates. Polynomial-time reductions in an NP-completeness theorem preserve decision reducibility, not linear Boolean circuit complexity. Even the MCSP encoding proposition is about random-access output-bit computation under its specified reduction model; it does not assert a gate-count bound for the fixed-length function `x ↦ 1[x∈PEqualNP.SAT]`. The local MCSP review already warns that total truth-table MCSP, partial MCSP, circuit bases, thresholds, and output lengths cannot be conflated ([synthesis/FPT notes §4](../papers/synthesis-fpt.md)).

### Subsequent SAT-to-MCSP result: random-oracle scope

Rahul Ilango, “SAT Reduces to the Minimum Circuit Size Problem with a Random Oracle,” first posted as ECCC TR23-165 (5 Nov 2023), revised 5 Mar 2025, and published in *SIAM Journal on Computing* 55(3), June 2026, FOCS 2023 special section, pp. FOCS23-309–FOCS23-359, DOI [10.1137/24M1652568](https://doi.org/10.1137/24M1652568). The ECCC revision fixes a multi-output Lupanov issue in §6.2. The primary abstract reports the central theorem: with probability one over a uniformly random oracle `O`, there is a P/poly reduction from NP-hard hypergraph vertex-cover approximation to MCSP for circuits with access to `O`; an oracle-uniform reduction is also available. It also gives candidate uniform deterministic polynomial-time SAT-to-MCSP and SAT-to-`K^t` many-one reductions if the random oracle is heuristically instantiated by cryptographic hash functions. The paper's MCSP definition is based on a truth table and a size threshold, with concrete fan-in-two AND/OR/NOT circuits.

Review depth is limited: the ECCC PDF's metadata, abstract, and MCSP definition/model were inspected, but fetching the theorem and proof pages repeatedly timed out; the exact theorem numbering and internal gate-count constants are therefore left unreported. The SIAM publication metadata and DOI were checked. Crucially, the unconditional theorem is **relativized to a uniformly random oracle** and its hard source is vertex-cover approximation. The SAT reductions obtained by hash instantiation are candidate/heuristic unrelativized reductions, not an unconditional theorem that ordinary SAT reduces to MCSP. In either reading, the result concerns polynomial-time decision reductions and the MCSP oracle model; it gives no small Boolean-circuit implementation of a reduction from Fw to the local marker-string function, no target output-length accounting for that function, and no additive/multiplicative gate-overhead bound that would transfer a linear circuit lower bound. It is important subsequent context for SAT–MCSP decision reducibility, but does not subsume or contradict the local Fw-to-marker circuit-size argument.

## Succinct SAT and marker-string encodings

Standard succinct-Cook–Levin reductions represent an exponentially long formula by a small circuit that outputs its indexed clauses. Ryan Williams's published CCC 2011 paper “Non-Uniform ACC Circuit Lower Bounds” (DOI [10.1109/CCC.2011.36](https://doi.org/10.1109/CCC.2011.36)) discusses this type of succinct NEXP-to-3SAT representation in Fact 3.1 of the full author manuscript: a polynomial-time reduction outputs a circuit of polynomial size describing a formula of exponential length (author manuscript, pp. 4–5). That construction is a succinct instance, not a direct linear-size map from each input to the ordinary serialized SAT-string function at comparable input length. It therefore does not by itself transfer the Fw lower bound to the local marker language. This source is adjacent representation context; its succinct formula fact was not used to prove the local reduction.

The marker map has stronger requirements than a standard satisfiability-preserving reduction: it must make the **entire output word** exactly a legal PEqualNP encoding when the fixed-width source is valid, and make it rejected when any identifier is zero. Merely preserving satisfiability on valid formulas does not settle how malformed source strings behave because Fw is total and rejects them. The local paper-level map handles this with the nonzero ID shift and contradiction override. The O(n) detector/repair cost is part of the theorem transfer, not a serialization detail that can be omitted.

## Prior-art comparison and classifications

| Candidate connection | Established content | Relation to local SAT-string theorem |
|---|---|---|
| Valiant projection reductions | Full text defines variable/constant substitution and Boolean complement projections; projection is a circuit-complexity-tight reduction model (1982, pp. 254–256). | General method for model-matched lower-bound transfer. Local marker map is not a projection because invalid-ID repair is conditional; its explicit circuit overhead must be charged. |
| Murray–Williams MCSP reductions | Full-text NP-hardness barriers for specified reduction classes; unary/binary MCSP encoding equivalence by a local-output reduction (CCC 2015 Appendix A; journal 2017). | Does not identify the marker SAT function with MCSP or imply its gate lower bound. MCSP encoding conversion is a different decision predicate/parameter representation. |
| Ilango SAT-to-MCSP with random oracle | Published 2026; abstracts a probability-one P/poly reduction from hypergraph vertex-cover approximation to oracle-MCSP; hash instantiation yields candidate SAT-to-MCSP reductions. | Random-oracle result and heuristic hash candidates are decision reductions, not a standard-world small-gate reduction to the exact marker SAT function. No linear-overhead transfer follows. Theorem/proof pages were unavailable in this review. |
| Succinct Cook–Levin | A small circuit describes a much larger 3-SAT instance; relevant to NEXP/succinct-complexity reductions. | Exponential output expansion and different input function prevent a direct linear-size transfer to ordinary fixed-length PEqualNP strings. |
| Yianni–Allahyar Fw-to-PEqualNP map | Existing local paper-level reduction with `N_w=2n+14m` and `≤n+O(w)` B₂ overhead, recorded in the full review. | Closest direct source comparison. Gives `(5/7)N−o(N)` on a sparse sequence if the map and external source theorem are accepted; independent formal proof remains open. |

**Correctness:** the external Valiant and Murray–Williams mathematical sections were full-text reviewed; the Williams succinct fact was read in the author manuscript and treated only as adjacent context. Ilango's abstract and MCSP definition were reviewed, but theorem/proof pages were unavailable; theorem specifics beyond the abstract are intentionally not asserted. The local Fw-to-marker map was taken from the repository's existing paper-level audit and was not re-proved or Lean-checked in this task. **Publication:** Valiant is a 1982 proceedings/monograph chapter; Murray–Williams is a published ToC article with CCC precursor; Williams is peer-reviewed CCC 2011 with an author-posted full manuscript; Ilango is published in SIAM J. Comput. 55(3) (2026), with ECCC revisions and FOCS 2023 version. **Novelty:** no new local theorem or originality claim. The existing map is a specific reduction application; whether its exact semantic and size accounting has prior published equivalents is unresolved.

## Actionable next work

1. Formalize a generic Lean composition lemma for exact-length Boolean reductions with explicit B₂ implementation circuits and an additive overhead theorem.
2. Independently prove the marker output is the exact target code at length `N_w`, including the zero-ID contradiction branch, and formalize the `3mw−1+6(w+2)` gate ceiling.
3. Compare the proved local overhead with the coefficient margin before treating the transferred bound as improved: replacing `n` source bits by about `2n` target bits while paying about `n` gates explains the `5/7` coefficient.
4. Seek reductions with lower output overhead or a semantically invalid target code for zero identifiers that avoids global clause repair. Any such improvement must retain injectivity for all nonzero fixed-width IDs and exact parser behavior.

**Search boundary:** searches included circuit projection reductions, local/random-access reductions, MCSP truth-table encodings, succinct 3-SAT, exact titles/authors and the existing local marker map. A broad search of every 3-SAT serialization or every complexity-theoretic reduction class was not performed. Search non-hits are not evidence of originality.

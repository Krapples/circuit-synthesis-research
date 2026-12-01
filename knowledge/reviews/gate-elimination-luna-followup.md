# Gate-elimination refinements: Luna source follow-up

**Reviewer:** Luna
**Date:** 2026-12-01
**Scope:** Prior art for coordinate restrictions, sequential gate elimination, multi-input substitutions, and constructive refinements relevant to the repository's counted-NOT `gate_elim_at`/`fix_many` arguments and free-NOT AIG restriction lemmas. This is a selected source review, not an independent proof audit of the local Lean results.

## Executive comparison

The closest established template to a repeated restriction proof is Schnorr's gate elimination for parity: each chosen restriction both removes gates and leaves the same hard function (or its complement) on one fewer variable. In the unate basis `U₂` this proves the exact parity size `3(n−1)`; in the complete binary basis `B₂`, parity has size `n−1`. These are basis-specific theorems, not a universal saving for fixing an essential variable.

Golovnev–Hirsch–Knop–Kulikov (GHKK) formalize a broad class of gate-elimination arguments and construct gadget-composed functions on which every allowed substitution in that framework removes only a bounded amount of the chosen subadditive measure. This limits a proof method for a specially constructed family; it is not a theorem that gate elimination cannot prove stronger bounds for other functions or stronger potentials. The later explicit lower-bound literature uses more tailored substitutions and potentials, including affine-disperser arguments, and therefore fits outside a blanket reading of the barrier.

Recent Carmosino–Dang–Jackman preprints turn selected elimination proofs into deterministic refuters and, separately, formalize simplification as a convergent term-graph rewrite system in De Morgan and `{AND, OR, XOR}` bases. Their work reinforces two useful distinctions: a lower-bound proof can carry an algorithm for finding counterexamples, and simplification order/confluence depends on the basis. Neither result proves the repository's general `fix_many` lemma or transfers a counted-NOT saving to free-NOT AIGs.

## 1. Schnorr's parity elimination: exact but function- and basis-specific

Claus-Peter Schnorr, “Zwei lineare untere Schranken für die Komplexität Boolescher Funktionen,” *Computing* 13(2), 155–171 (1974), DOI [10.1007/BF02246615](https://doi.org/10.1007/BF02246615). The original German journal text was not available in this pass. The exact parity statement and proof were read in Wegener, *The Complexity of Boolean Functions* (1987), Theorem 3.1, printed pp. 125–126 (available scanned chapter), and cross-checked against the 2026 ECCC TR26-260 Rev. 1 discussion, pp. 3–4. Thus this is a full theorem/proof review through later sources, not a direct full-text review of Schnorr's original.

For parity `XOR_n` and its complement, the reviewed statement is

\[
C_{B_2}(XOR_n)=n-1,\qquad C_{U_2}(XOR_n)=3(n-1),\quad n\ge2.
\]

Here `B₂` contains every binary Boolean gate; `U₂` excludes XOR/equivalence gates and counts the remaining unate binary gates, with NOT phases handled by the stated convention. For the `U₂` lower bound, start at the first gate in topological order; its inputs can be taken as distinct primaries. If either primary were used only there, fixing the other so that this `U₂` gate becomes constant would make the restricted output independent of the first, contradicting parity's dependence on every remaining primary. Thus one input has a second reader. Fix that input to collapse the first gate and eliminate the other reader; if that second reader is downstream, rewire/simplify and eliminate its children. The paper accounts for at least three gates per step while the residual remains parity or its complement. Induction gives `3(n−1)`; a three-gate XOR gadget gives equality. The proof depends on the residual-function invariant and on the extra propagation available for AND-type gates. The constant-restriction argument does not eliminate an XOR-type gate in `B₂`.

**Local use:** this is a precedent for sequential restrictions only when every intermediate residual stays in a class with a proved per-step gate debit. It does not imply “every essential input saves two gates,” and it does not license iterating a saving if the chosen bit assignment can make later designated inputs inessential. The repo's ordered `fix_many` has explicit witnesses that each next input remains essential; preserve that obligation and the target-specific assignment order. `U₂`/counted-NOT savings and free-NOT phased-AND savings require a separate model map; do not copy the numeral 2 or 3 between them.

## 2. GHKK: formal framework and a scoped limitation

Alexander Golovnev, Edward A. Hirsch, Alexander Knop, and Alexander S. Kulikov, “On the Limits of Gate Elimination,” 41st MFCS 2016, LIPIcs 58, Article 46, pp. 46:1–46:13, DOI [10.4230/LIPIcs.MFCS.2016.46](https://doi.org/10.4230/LIPIcs.MFCS.2016.46). Published Dagstuhl PDF full text reviewed, especially §2's prior results and §3.1–3.4 (printed pp. 46:4–46:9); Theorem 3 and Theorem 5 and their proofs were read.

GHKK define a general elimination proof by a nonnegative measure `μ`, substitution family `S`, function family `F`, gain, and stopping condition. It must show: (i) large measure implies large gate count; (ii) restrictions preserve `F` or hit the stop case; and (iii) each step decreases `μ` by the claimed gain (§3.1). A substitution replaces a set `R` of `m` variables by functions of the variables outside `R`; this is more general than fixing `m` variables to constants.

Their **Theorem 3**: if `g` is weakly `m`-stable—after fixing variables outside any selected set of at most `m` coordinates, the gadget can be made identically 0 or identically 1 on the selected coordinates—then for any Boolean `f`, the composition `h=f∘g` satisfies `μ(h)-μ(h|ρ) ≤ m·μ(g)` for every `m`-substitution and every subadditive complexity measure `μ` (§3.3, pp. 46:7–46:8). **Theorem 5** extends the conclusion for the input-counting potential `μ_α=gates+α·inputs` when `g` is `m`-stable, with loss at most `m(gates(g)+α)` (§3.4, pp. 46:8–46:9). Their majority construction gives a direct gates-only instance: Lemma 1 bounds any `m`-substitution loss by `4.5(2m+1)m` for `h◇MAJ_{2m+1}` while keeping its circuit complexity within `4.5(2m+1)n` of that of `h` (§3.2, p. 46:7).

These results show that a general substitution/potential framework cannot force arbitrarily large progress on every residual in its covered composed families. They do **not** refute GHKK-external methods, nor do they say that every constant-restriction argument has such a barrier. Indeed, the paper catalogs distinct substitutions and measures behind 2n, 2.5n, 3n, 3.01n, and 3.1n lower bounds (§2, pp. 46:4–46:5). The 2016 examples are function-complexity limits for that framework, not limits on lower bounds for an unrelated fixed encoding or on exact finite-instance certificates.

**Local use:** treat the local repeated coordinate restriction as a proof tuple `(family of residual functions, permitted assignment rule, measure, per-step debit, stop condition)`. To strengthen the `2k` term, a new argument needs a better debit on the actual restricted slices and an invariant proving all later restrictions remain legal. GHKK's scoped limitation is a warning to test for substitution-resistant gadgets, not a no-go theorem for the repository target.

## 3. Constructive refuters: selected elimination proofs are algorithms

Marco Carmosino, Ngu Dang, and Tim Jackman, “Constructive Separations from Gate Elimination,” arXiv:2604.23958 (posted 2026-04-27; no publication venue verified in this pass). The arXiv full text's basis definitions, MUX elimination, and refuter sections (§§2.3, 3, 4.1–4.2; Theorems 4.1, 4.3 and 4.5) were reviewed. Their basis notation distinguishes De Morgan gates from `B₂` and counts binary gates; the De Morgan size convention here does not charge unary NOTs.

Theorem 4.1 gives a polynomial-time refuter: for a De Morgan circuit on `n+N` inputs, `N=2^n`, with fewer than `2N+log N−2` binary gates claiming to compute `MUX_n`, it constructs an input where the circuit errs (§4.1). The elimination fixes a data-variable block: either the candidate circuit omits a still-essential data input, or a topological-minimal reading gate and its consumer are removed; then an address bit is fixed and the residual remains a smaller multiplexer. The bound is an elementary, loose lower bound compared with known MUX upper bounds. The affine-disperser refuter is a different construction: Theorem 4.3 gives an affine refuter against `B₂` circuits of size `3n−4d(n)`, using the potential `μ=σ+η` (binary gate count plus number of primary inputs read), and reduces the problem to finding a large affine subspace on which the candidate is constant (§4.2). This demonstrates how elimination can supply witnesses, but it uses special function/substitution structure and a potential beyond plain gate count.

**Local use:** the proof style suggests pairing each lower-bound package with a witness-extraction routine for a circuit below the bound. For a fixed SAT string, such a routine is only meaningful if the target truth table can be evaluated at the queried input and the local encoding/model is pinned. The MUX and disperser bounds do not transfer to PEqualNP merely because their proofs use restrictions.

## 4. Convergent simplification: formalization opportunity and basis warning

Marco Carmosino, Ngu Dang, and Tim Jackman, “Convergent Gate Elimination and Constructive Circuit Lower Bounds,” arXiv:2602.17942 (posted 2026-02-20; no publication venue verified in this pass). Full arXiv source reviewed for §§3–5, Appendix B/C and informal/precise Theorems 3.14 and 5.4; no local build or machine-readable certificate replay.

The paper constructs convergent formula and term-graph rewrite systems for the De Morgan and `{AND, OR, XOR}` bases: simplification terminates at a unique normal form regardless of rewrite order (Theorem 3.14). It reports that analogous simplification systems for `U₂` and `B₂` are not confluent because NOT gates can be absorbed in different directions, yielding distinct normal forms (§4, Observation 4). Theorem 5.4 gives a deterministic efficient refuter against any De Morgan circuit with fewer than `3(n−1)` binary gates computing `XOR_n`; this is a constructive reformulation of Schnorr's parity result, not a stronger gate bound. Their distinction between equivalent gate-cost models and equivalent rewrite behavior is important: constant-factor or free-NOT size simulations need not preserve a canonical simplification procedure.

**Local use:** the normal-form system is an implementation/formalization idea for deterministic constant propagation, but it is not the local Lean proof of reader savings. A local rewrite engine should specify phase normalization, duplicate/constant elimination, shared-node redirection, and cost accounting. Any confluent simplifier for the local exact basis must be proved independently; the source explicitly warns that basis equivalence does not guarantee confluence.

## 5. Later refinements and relation to the local result

Mishra–Santhanam, ECCC TR26-260 Rev. 1 (2026-11-03), Theorem 1.1 and §1.4 (pp. 1–3), is a full-text reviewed subsequent development already summarized in [`multiplicative-complexity-prior-art-audit.md`](multiplicative-complexity-prior-art-audit.md). It improves explicit `B₂` lower bounds through independent affine parameters and a dynamically updated parameterization; the proof still controls nontrivial residuals under its chosen affine substitutions. This is a counterexample to interpreting GHKK as forbidding all later progress, not a result about local fixed-coordinate SAT strings.

The repository's `gate_elim_at`/`fix_many` and `restrict_eliminates` are project results. The current research notes characterize the former as a counted-NOT restriction saving two gates when both one-variable restrictions remain nonconstant, followed by sequential fixing while a chosen set remains essential; the latter is a free-NOT binary-AIG restriction removing readers under its own representation. The GHKK, Schnorr, and refuter results do not establish those exact statements. They also do not make the models interchangeable. The paper-level classification remains: established classical methods and parity special cases; local Lean formulations are formalization/application candidates; exact local refinements and novelty remain unresolved pending independent proof review and equivalent-formulation search.

### Actionable checks for Sol

1. Keep the ordered survivor-essentiality witnesses explicit in every use of `fix_many`; do not replace them with “the inputs are essential in the original function.”
2. When attempting a >2-per-step gain, identify the intermediate residual family and prove that the prescribed next slice stays in it. Check the local encoding for pair-funnel-like restrictions before adopting the existential reader-cap argument.
3. Separate “a gate is deleted” from “the minimum circuit for the restricted function is smaller”: state the allowed constant propagation and output/phase rewiring and account for counted unary NOTs.
4. Compare potentials on exact local slices. The known progression from plain gate count to `gates+α·inputs` and structural/affine potentials is a proof-design pattern, not a numeric transfer.
5. Explore refuter extraction for local finite truth tables as an algorithmic corollary, but state its runtime in table length and do not present it as a circuit lower-bound strengthening.

## Search and evidence limits

Queries covered “gate elimination fixing inputs pivotality,” “fix many circuit gates restriction,” “Schnorr parity gate elimination,” “limits of gate elimination substitution measure,” and citation chains through GHKK, Schnorr/Wegener, Carmosino–Dang–Jackman, and the current ECCC explicit lower-bound survey. Full mathematical sections were reviewed for GHKK and the two 2026 arXiv preprints. Schnorr's original closed German article was metadata-only; his exact theorem/proof was checked in Wegener and later primary discussion. No systematic dissertation or non-English search was performed. No equivalence/no-match is an originality claim.

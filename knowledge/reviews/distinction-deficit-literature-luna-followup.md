# Luna follow-up: exact synthesis parameters near distinction deficit

**Date:** 2026-12-01. **Scope:** bounded independent search for external parameters equivalent to the repository's complete-table gate excess, provider-frontier cofactor diversity, or affine certificate-space deficit. This supplements the existing parameter-equivalence reviews; it does not claim the literature search is exhaustive or prove the local FPT theorem.

## Local statement pinned before comparison

The repository's complete-frontier claim takes a **complete truth table** of length `L=2^m`, all `m` declared inputs essential, and a connected trimmed fan-in-two AND/OR DAG. For `B` binary gates, excess is `e=B-m+1`; the counted-NOT variant uses `s=e+q`. Claimed time is `g(s)L^c` for a fixed `c`. At one provider frontier, the proof sketch bounds reachable patterns and distinct target residual cofactors by functions of `s`; cofactor diversity is a *derived state bound*, not its own input parameter. A separate affine quotient deficit `d=r−1−dim(U₀)−dim(V₀)` is used only in a capped regional fixed-certificate completion routine.

The local implementation audit remains material: `complete_frontier.py` has subset iteration over unused primaries at repeated-provider stages, with a raw possible `L^{O(s)}` factor. The literature reviewed here neither proves that runtime is `g(s)L^c` nor refutes a separate abstract algorithm. See [complete-frontier notes](../../sat-search/NOTES_COMPLETE_FRONTIER.md), [parameter boundary audit](distinction-deficit-fpt-equivalence-audit.md), and [equivalent-formulations batch](distinction-deficit-equivalent-formulations-batch.md).

## What the nearby results actually parameterize

### 1. Total gate budget is a distinct, elementary FPT parameter

For a fixed finite fan-in-two basis, let `k` be the **total** number of gates. Enumerating topologically ordered circuits gives at most `(c(m+k)^2)^k(m+k)` labeled candidates for a basis-dependent constant `c`; evaluating each on an explicit `L`-bit truth table costs `O(kL)`. Since `m=log₂L`, the factor `(m+k)^{O(k)}` can be absorbed into `h(k)L^C` for a fixed `C`. Thus exact minimum synthesis is trivially FPT in the *total gate threshold* `k` on an explicit truth table. This is a direct enumeration argument, not a new paper theorem.

This does **not** give FPT in excess. Substituting `k=m−1+e` yields a raw enumeration scale `L·2^{O((m+e)log(m+e))}`. At fixed `e`, this is generally `L^{O(log m)}`, not `g(e)L^C` with a fixed exponent. The distinction is useful: the local claim seeks an FPT algorithm parameterized by an *additive overhead over the number of essential inputs*, which is stronger than the standard size-parameter enumeration.

### 2. Ordered residual diversity means OBDD width only under an order

For a fixed variable order, a prefix assignment induces a residual function on the unassigned suffix. Equal residuals are merged by reduced ordered BDDs, so the number of distinct residual functions at a cut is the levelled OBDD width there. Bryant's canonicality result is full-text reviewed in the local [equivalence audit](distinction-deficit-fpt-equivalence-audit.md), and de Melo–Oliveira's FPT minimization takes the width of a **supplied** ODD as parameter (Theorem 20; full review linked below). These are exact state-count facts for an ordered representation. They do not identify residual diversity at one provider frontier with DAG excess or solve unknown-topology AND/OR circuit synthesis.

Partial-table completion changes the problem: Kristensen–Miltersen prove NP-completeness for minimum fixed-order OBDD completion from an explicitly encoded ternary truth table (Theorem 1). Oliveira et al. formulate exact BDD minimization of an incompletely specified function as a fixed-order binate/closed-cover optimization problem. Neither result is a contradiction to the complete-table frontier claim; each is a warning against silently lifting a total-table theorem to partial labels.

### 3. Global subfunction counts are aggregate bounds, not an excess parameter

The reviewed Szegedy thesis defines `N(f)=Σ_{A⊆X}N(f,A)`, counting residual functions over *all* variable subsets, with the remaining variable set part of identity; it reports Uhlig's result that `N(f)=O(2^m)` characterizes the linear-size circuit regime up to constants. This aggregate does not fix the additive gate excess: linear size permits `B=Θ(m)` and does not imply `B=m−1+O(1)`. Uhlig's 1991 abstract and Jukna's textbook restatement give examples with nearly maximum global subfunction count (about `3^m`) but linear-size (`≤2m`) and logarithmic-depth circuits. Thus high global diversity is not a monotone proxy for circuit cost. Historical claims whose primary texts were unavailable remain secondary-source reports, as documented in the earlier [subfunction-count batch](distinction-deficit-equivalent-formulations-batch.md).

### 4. Other FPT neighbors keep different inputs or structural promises

- **Carmosino–Dang–Jackman, STACS 2026, Theorem 8 / Appendix D Theorem D.11.** Their `f`-Simple Extension problem receives a complete table and fixed base function `f`, then asks whether a larger function is an exact simple extension. The FPT/P-time result relies on enumerable few optimal base circuits, linear base size, and bounded fan-out; the XOR specialization is polynomial. It is not minimization from a truth table parameterized by `B−m+1`.
- **Capelli et al., SAT 2026, Theorem 18.** A supplied Boolean circuit of treewidth `w` can be compiled to a tree-decomposable decision diagram of width `2^{O(w)}` in `2^{O(w)}|X||C|` time. The local graph fact `tw≤e+1` can therefore give a post-witness representation bound, but the algorithm starts with a circuit and does not search unknown topologies or prove a minimum-gate synthesis bound.
- **Affine certificate deficit.** The local `d` is a quotient dimension of two fixed certificate-family direction spaces after requiring exact cross-intersection one. No reviewed parameterized theorem takes that input and outputs arbitrary circuit synthesis. It is not the count of ordinary truth-table cofactors and not the cycle rank `e`.

The full relevant mathematical sections and limitations for these two recent FPT neighbors are recorded in the existing [second-pass review](distinction-deficit-second-pass.md); they are not repeated as fresh reviews here.

## Search findings and actionable comparison

Search terms covered parameterized MCSP/exact circuit synthesis by gate budget, gate excess above input variables, structural excess/cyclomatic number, residual cofactor or distinct subfunction counts, OBDD/ODD width, affine-certificate dimension, teaching/distinguishing-set terminology, and circuit-extension algorithms. Primary-source searches and citation trails surfaced the sources listed in the sidecar. The closest exact matches are fixed-order OBDD residual states and global subfunction-count theorems; neither has the local input model, unknown shared AND/OR topology, and additive excess parameter together.

**Classification:**

- Local complete-table excess-FPT: **unresolved novelty question**; the present search did not identify an equivalent published theorem. This is not an originality claim, and the local runtime/completeness obligation remains open.
- Residual cofactor diversity: **established ordered-state measure**, but only for fixed-order decision representations; its role as a direct FPT parameter for arbitrary DAG synthesis is open.
- Affine deficit: **internal capped regional coordinate**; no external exact match was identified, but its formal definition/reduction must be pinned before a broad equivalence search can be meaningful.
- Total gate threshold: **straightforward enumeration parameter**, weaker than additive excess when the number of essential inputs grows with the truth table.

**Next useful mathematical obligation:** define `w(X)` as the number of distinct target residuals for reachable provider patterns at a fixed frontier and prove or refute that `w(X)` alone bounds all remaining provider-use, port, and completion choices by a parameter-only factor. Separately give a fixed-exponent analysis of the current subset loops. Do not infer either result from OBDD width or global `N(f)`.

## Review status

Bryant, de Melo–Oliveira, Kristensen–Miltersen, Oliveira et al., Szegedy, Korshunov, Uhlig (secondary restatement), and Jukna (secondary restatement) are covered by existing source sidecars and reviewed notes linked above. Carmosino–Dang–Jackman and Capelli et al. have full-text primary reviews in the existing second-pass source register. This follow-up read those records and compared their stated models and parameters; it did not repeat every theorem proof. No code, tests, or Lean build were run.

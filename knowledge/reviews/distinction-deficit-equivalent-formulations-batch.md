# Distinction counts, residual functions, and circuit size

**Review date:** 2026-12-01. **Scope:** equivalent and nearby formulations of the repository's complete-frontier “distinction” quantities. This pass adds older subfunction-count literature to the fixed-order OBDD comparison. The primary Russian-language sources cited by later surveys were not obtained; theorem statements attributed to them are marked as secondary-source reports.

## Local parameters remain three different objects

The repository's complete-table result is parameterized by allowed circuit overhead (s=e) (monotone) or (s=e+q) (counted NOT), for a complete truth table of length (L=2^m). The frontier proof derives at most (2^s) target residual cofactors at a fixed state, along with separate bounds on surviving provider bits and port occurrences. The code's subset loops and state-completeness obligation remain open; see the [second-pass audit](distinction-deficit-second-pass.md) and the [local equivalence audit](distinction-deficit-fpt-equivalence-audit.md).

The phrase “distinction deficit” therefore has no single established mathematical referent here. Keep separate: (i) edge excess (e=B-m+1), (ii) number of residual target functions at one particular provider frontier, and (iii) affine certificate-space quotient dimension (d) in the fixed-certificate regional completion routine. The new classical analogue below is a **global aggregate** over all variable subsets and is not any of these parameters.

## Fixed-order residual states

For a fixed variable order (pi), every prefix assignment (alpha) induces a residual Boolean function (f|_alpha) on the unassigned variables. In a complete levelled OBDD, equal residual functions merge into one state; the number of distinct residuals at a cut is that cut's width. In a reduced OBDD nodes may skip levels, so the clean invariant is the residual-function equivalence-class count, or else a complete/levelled representation. This is an exact state-count interpretation for an ordered decision representation, not an equivalence with arbitrary fan-in-two circuit excess.

The repository's [OBDD/deficit audit](distinction-deficit-fpt-equivalence-audit.md) records the closest parameterized neighbor: de Melo–Oliveira minimize an **input** ODD/OBDD by width, retaining fixed-order semantics. They do not take a truth table and parameterize arbitrary circuit synthesis by residual diversity. Kristensen–Miltersen's NP-completeness result for minimum fixed-order OBDD completion from a ternary table separately warns that partial specifications change the problem.

## Global number of subfunctions (N(f))

Szegedy's 1989 thesis defines, for (X) the (n) variables and (A\subseteq X), (N(f,A)) as the number of distinct functions on (A) obtained by assigning constants to (X\setminus A), and
\[
N(f)=\sum_{A\subseteq X}N(f,A).
\]
The set of remaining variables is part of the subfunction identity. This counts residuals over **all** fixed-variable subsets, not just one order's prefixes or the repository's provider-frontier states.

Szegedy's thesis attributes to Uhlig (1973) the theorem: if (N(f)\le c2^n) for constant (c), then (f) has linear-size circuit complexity. It further states the converse upper direction in an asymptotic class form: linear-size circuit families have (N(f)=O(2^n)), with constants depending on the size constant (thesis §4.0.6 and surrounding discussion; statement cited there to Uhlig). The thesis notes that Turán strengthened the first direction to a synchronous linear-size circuit, via a bounded-width, linear-size oblivious read-once branching program. The exact older Uhlig and Turán proof texts were not reviewed in this pass; use the thesis as the reviewed source for these statements, not as a substitute for an exact local reduction.

This is an aggregate characterization of the **linear-size regime**, not a parameterized optimization theorem. A circuit with (B=m-1+e) and constant (e) is certainly linear-size and hence falls in the aggregate regime, but (N(f)=O(2^m)) only yields (B=O(m)); it does not force (e=O(1)), give (g(e)L^c) synthesis time, or control the repository's frontier state components. It is a useful vocabulary and possible structural consequence, not a direct algorithmic transfer.

## High global subfunction diversity can coexist with small circuits

Uhlig's FCT 1991 paper “Boolean Functions with a Large Number of Subfunctions and Small Complexity and Depth,” LNCS 529, pp. 395–404, DOI 10.1007/3-540-54458-5_84, has no accessible full text in the sources located here; its Springer/ResearchGate records and later full-text statements were checked at abstract/metadata level. The abstract states that there are functions with about the maximum (3^n) subfunctions, but complexity about (2n) and depth about \\(\log_2 n\\). Jukna's textbook draft §6.6 p.178 independently reports the more precise form: about (3^n) subfunctions with a circuit of depth \\(\log n\\) and at most (2n) fan-in-two Boolean gates. Thus high **global** subfunction count alone does not imply high circuit size or depth.

Korshunov's full 2012 survey, §2.16-II (Russian Math. Surveys 67(1), pp. 93–165; English PDF pp. 144–145), reviews the older line under (R(f)), the number of all subfunctions, with (2^n\le R(f)\le3^n). It reports Toom's upper bound for functions with few subfunctions, and Uhlig's results: (R(f)\asymp 3^n) is compatible with linear-size standard-basis circuits; a 1974 result also places functions requiring Ω(2^n/n)-scale circuits inside classes with at least γ(3^n) subfunctions for fixed γ. The 1967/1973 primary sources were not obtained, and the survey's OCR for Toom's exact upper-bound expression and one Uhlig gate-bound symbol is ambiguous; those formulae are intentionally not restated as exact theorems here. The robust 1991 (3^n)/(2n) counterexample is supported by the paper abstract and Jukna's full textbook text.

The combined lesson is not that subfunction count is useless: (N(f)=O(2^n)) characterizes a linear-size class under the cited theorem, while a very high count can still contain both linear-size and exponentially large circuit examples. It cannot be treated as a monotone scalar proxy for the particular circuit's excess.

## Comparison and local research consequences

| Quantity | What it counts | Model/input | Relation to repository |
|---|---|---|---|
| (e=B-m+1) | Extra binary reads above a tree baseline in a trimmed candidate circuit | Unknown single-output AND/OR DAG; full table | Local synthesis parameter; no external equivalence found |
| Frontier residual diversity | Distinct target cofactors for reachable provider patterns at one fixed state | State of the complete-frontier search | Derived bound (\le 2^s); does not alone determine provider/port choices |
| OBDD cut width | Distinct residuals after prefixes of one fixed variable order | Ordered decision representation of known (f) | Exact state measure inside OBDD model; not arbitrary-DAG gate excess |
| (N(f)=\sum_A N(f,A)) | All distinct residual functions over all remaining-variable sets | Global function invariant; full function | Linear-size regime criterion, not excess-FPT and not local affine deficit |
| Affine deficit (d) | Quotient dimension of fixed exact certificate-family direction spaces | Specific regional completion subproblem | Separate capped implementation coordinate; no uniform FPT established |

Actionable next step: formalize the local provider-frontier diversity (w(X)) and prove or refute a bound of all other state choices in terms of (w(X)) alone. Do not infer such a bound from global (N(f)), OBDD width under one order, or an (O(n)) circuit upper bound. The most transferable older proof idea is Uhlig/Turán's move from aggregate subfunction constraints to a bounded-width read-once branching program; whether a *candidate circuit excess* yields the same intermediate object is an open reduction question.

## Source coverage and evidence grades

- **Full mathematical text reviewed:** M. Szegedy, *Algebraic Methods in Lower Bounds for Computational Models with Limited Communication*, PhD thesis, University of Chicago, 1989, §4.0.6; A. D. Korshunov, “Computational Complexity of Boolean Functions,” Russian Mathematical Surveys 67:1 (2012), 93–165, §2.16-II.
- **Full mathematical text reviewed (secondary statement):** Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*, draft V7, §6.6 p.178, for the Uhlig 1991 counterexample.
- **Abstract/metadata only:** Dietmar Uhlig, “Boolean Functions with a Large Number of Subfunctions and Small Complexity and Depth,” FCT 1991, LNCS 529, 395–404, DOI 10.1007/3-540-54458-5_84.
- **Cited through the full Korshunov survey; primary text unavailable:** A. Toom (1967/English 1968), D. Uhlig (1973, 1974), and the exact theorem proofs in those papers.
- No local implementation, proof, or test was run. The local distinction-deficit-FPT novelty question remains unresolved; this pass establishes only that the closest named/global measures are definitionally different and that global subfunction counts are not a monotone circuit-cost surrogate.

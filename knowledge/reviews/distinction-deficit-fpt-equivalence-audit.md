# “Distinction-deficit FPT” equivalence audit

**Status:** open terminology / no equivalent theorem identified. This audit pins the local quantities and checks the closest exact residual-state literature. It does not establish novelty from absence of a matching result.

## Finding

The repository does not define a parameter or theorem named **distinction-deficit FPT**. Its current complete-table FPT result is parameterized by circuit overhead / repeated-read excess, and the number of residual cofactors is a derived frontier-state bound. A separate affine certificate-space deficit appears in one regional exact-completion routine, but that routine has a fixed implementation cap and is not a whole-function synthesis FPT theorem.

The closest exact mathematical analogue to “number of distinctions” is the number of distinct residual Boolean functions after a fixed prefix in an ordered decision diagram. Bryant’s reduced ordered BDD identifies equal residual functions canonically. That is an equality-class count (a width/state measure), not a deficit parameter and not a minimum arbitrary AND/OR/NOT circuit synthesis result. The closest parameterized BDD minimization theorem takes the width of an input OBDD as parameter; it optimizes OBDD width/size under fixed order and does not synthesize an arbitrary gate DAG from a truth table.

## Exact local definitions

### Complete-frontier algorithm

The local theorem concerns a **single-output complete Boolean function supplied by its full truth table**, with all declared primaries essential, implemented by a connected trimmed fan-in-two circuit. For (m) essential inputs and (B) binary gates, the binary read excess is (e=B-m+1). In the signed model with (q) counted unary NOT gates, total cost is (m-1+e+q). The complete-frontier algorithm is parameterized by the allowed overhead (s=e) in the monotone case or (s=e+q) in the counted-NOT case; its running time is stated as (g(s)L^{O(1)}), where (L=2^m) is explicit truth-table length. Thus this is FPT in the circuit-overhead parameter relative to the explicit table, not polynomial in arity.

At a frontier (X), the state tracks provider-use counts, reachable provider patterns, and the target cofactor associated with each pattern. The proof bounds surviving provider bits by (s), remaining port occurrences by (2s), and distinct target cofactors by (2^s) for fixed (X). Those are consequences of the overhead bound. The notes do not define a separate input parameter equal to cofactor diversity, nor show that diversity alone bounds the rest of the state or the synthesis search.

### Affine certificate-space deficit

In `sat-search/experiments/affine_completion.py`, `complete_affine` receives a leaf mask and fixed positive and negative certificate families. It first requires every cross-intersection to have size exactly one. Over (mathbb F_2), it computes direction spaces (U_0,V_0) of those families and the quantity

\[
d = r-1-\dim(U_0)-\dim(V_0),
\]

where (r) is the number of leaves. The quotient has dimension (d); the implementation enumerates its subspaces, lifts (U), derives (V=\operatorname{span}(U,p_0)^\perp), reconstructs an exact read-once cotree, then directly checks every prescribed certificate. The function has a hard `max_deficit` ceiling of 5. The local note describes this as a regional shortcut for fixed exact certificates. A fixed cap and finite experiment do not imply a uniform FPT theorem in (d); failure also does not rule out partial-table or at-most synthesis.

These three values must stay separate:

| Quantity | Definition / scope | Current status |
|---|---|---|
| Edge/read excess (e) or overhead (s) | Complete single-output circuit gate budget above the tree baseline | Local complete-table FPT theorem, runtime (g(s)L^{O(1)}) |
| Residual-cofactor diversity | Count of distinct target residual functions at one frontier/pattern state | State bound derived from (s), not an independent FPT parameter |
| Affine deficit (d) | Quotient dimension from fixed exact certificate-family direction spaces | Capped regional completion algorithm; no uniform FPT theorem established |

## Closest external equivalences and their limits

### Residual functions and ordered decision diagrams

For a fixed variable order, restricting a Boolean function by an assigned prefix produces residual functions on the remaining variables. Bryant’s ROBDD reduction merges nodes exactly when their represented subfunctions agree; the reduced graph is canonical for a fixed variable order (Theorem 1, pp. 678–680; the source PDF’s section 2 and reduction procedure). In a levelled/complete OBDD, distinct residual functions at a cut correspond to distinct states at that cut. This gives a precise interpretation of residual-cofactor diversity as a width/state count in that representation.

The equivalence stops there. OBDD state width constrains a read-once ordered decision process with a fixed order. It does not measure shared fan-in-two circuit excess. A reduced ROBDD can also skip variables/levels, so statements about a cut’s width should use a complete or levelled representation, or explicitly count residual classes rather than raw nodes on one nominal level.

### FPT OBDD width minimization

De Melo and Oliveira, “Second-Order Finite Automata,” define ODDs as layered ordered decision diagrams and give FPT width/size minimization algorithms parameterized by the width (w) of an **input ODD**. For deterministic input ODDs, their stated minimization time is (2^{O(|\Sigma|w\log w)}k^{O(1)}); for the more general case it is (2^{O(|\Sigma|w2^w)}k^{O(1)}) (Theorem 20 and surrounding discussion, pp. 3–4). A fixed variable order makes OBDDs a binary-alphabet special case. This is genuinely parameterized but the input already contains a width-(w) decision diagram and the optimized object remains an ODD for the same language. It is not an FPT algorithm from an explicit truth table parameterized by local excess, residual diversity, or affine deficit.

### Partial truth-table completion is a distinct, hard problem

Kristensen and Miltersen’s ECCC TR06-004 studies a ternary table (f:\{0,1\}^k\to\{0,1,\bot\}) explicitly encoded as a length-(2^k) string and asks for a minimum-size **fixed-order OBDD consistent with the specified entries**. Their Theorem 1 reduces graph coloring to such tables and proves the decision problem NP-complete (pp. 1–2). The complete-function, fixed-order OBDD minimization problem is polynomial via Bryant’s reduction, while allowing don’t-care entries changes the optimization problem. This is a useful semantics warning: neither complete-table frontier FPT nor residual-class counting transfers to sparse/partial specifications without an explicit reduction and analysis.

Oliveira, Carloni, Villa, and Sangiovanni-Vincentelli’s VLSI ’97 paper similarly fixes a variable order and chooses a total cover of an incompletely specified function with minimum BDD node count; its formulation is a binate/closed-cover problem solved by implicit enumeration (Sections 1, 3, 7–8). It reinforces the same boundary, but it does not supply a matching parameterized theorem.

### Myhill–Nerode and finite-state analogies

The analogy is structurally useful: two prefixes are equivalent when all continuations produce the same acceptance behavior; for Boolean functions this is equality of residual cofactors. That describes a quotient/state count. It is not by itself a parameterized synthesis theorem. No reviewed Myhill–Nerode or branching-program result gave an FPT guarantee for arbitrary shared AND/OR/NOT circuit synthesis from a complete table in the local excess or affine-deficit parameter. The exact relevant OBDD result above is the closest identified transfer, and its input representation and target model differ.

## Verdict and actionable correction

**Precise verdict:** the phrase “distinction-deficit FPT” does not currently identify a named internal theorem or a literature theorem with the same parameter, explicit input representation, and circuit model. Treat it as unresolved shorthand. The established local statement is **complete-table exact synthesis FPT parameterized by allowed circuit overhead (s), with explicit table length (L=2^m)**. Residual-cofactor diversity is a bounded state component derived from (s). Affine certificate-space deficit (d) is a separate bounded-search coordinate for regional fixed-certificate completion. Do not label either as an independent “distinction-deficit” result without a formal definition and reduction.

An equivalence claim would need to specify (i) whether the parameter is the number of distinct residuals, the gap from a baseline state count, (e), or (d); (ii) full versus partial table input and its encoding length; (iii) fixed variable order versus arbitrary circuit DAG; (iv) single versus multiple outputs; and (v) gate basis, fan-in/out, and counted NOTs. A productive next step is to state an explicit residual-class parameter on the complete-frontier instance and prove whether it bounds the number of provider bits, port occurrences, and local completion states independently of (e). Until then, the only proven FPT parameter remains (s).

## Reviewed sources

| Source | Review | Key evidence |
|---|---|---|
| Bryant, “Graph-Based Algorithms for Boolean Function Manipulation” (1986) | Full text | Fixed-order ROBDD canonicity and reduction by subfunction equality, Theorem 1 / pp. 678–680. [PDF](https://aima.eecs.berkeley.edu/~russell/classes/cs289/f04/readings/Bryant%3A1986.pdf) |
| de Melo & Oliveira, “Second-Order Finite Automata” (2021 preprint; journal publication 2022) | Full text | FPT width/size minimization parameterized by given ODD width; fixed-order OBDD corollary, Theorem 20 / pp. 3–4. [DOI](https://doi.org/10.1007/s00224-022-10085-w), [arXiv](https://arxiv.org/abs/2108.12751) |
| Kristensen & Miltersen, ECCC TR06-004 (2006) | Full text | Theorem 1: explicit ternary-table, fixed-order OBDD completion is NP-complete. [ECCC](https://eccc.weizmann.ac.il/report/2006/004/) |
| Oliveira et al., “An Implicit Formulation for Exact BDD Minimization of Incompletely Specified Functions” (VLSI ’97) | Full text | Fixed-order exact minimum BDD cover for incompletely specified function; implicit closed-cover formulation and NP-completeness. [PDF](https://sld.cs.columbia.edu/pubs/oliveira_vlsi97.pdf) |

## Local records consulted

- `sat-search/NOTES_COMPLETE_FRONTIER.md`, “Complete-function FPT audit” and “Typed affine ranks and completion.”
- `sat-search/experiments/affine_completion.py`, `complete_affine` and its quotient-subspace search.
- `knowledge/papers/synthesis-fpt.md`, “Follow-up audit: three parameters, not one ‘distinction deficit’.”
- `knowledge/RESEARCH_FRONTIER.md`, open wording and queue pointer.

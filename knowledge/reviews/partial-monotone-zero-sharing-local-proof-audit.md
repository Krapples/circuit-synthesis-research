# Local proof audit: partial monotone zero-sharing reduction

*Scope: source and proof-obligation scan of the repository's hardness reduction and related checks. No source note/code was edited; no tests or builds were run. Repository evidence status is quoted, not regraded.*

## The statement and model recorded locally

[`NOTES_SYNTHESIS_FOLLOWUP.md`](../../sat-search/NOTES_SYNTHESIS_FOLLOWUP.md#L163) states that arbitrary partial monotone synthesis is para-NP-hard in the sharing allowance `s`, even with exact hitting number `κ=M` supplied and `s=0` (`lines 165–168`). The reduction uses a fan-in-two monotone AND/OR circuit/formula size budget `b=M−1` on an explicitly listed partial truth table over `M` inputs. Only polynomially many rows are supplied; the note explicitly excludes complete explicitly supplied truth tables from the implication (`lines 188–191`). The cited antecedent in that note is Pitt–Valiant, Lemma 4.2; this audit did not review the external paper.

The row/hitting-set convention is supported by the implementation in [`antichain_search.py`](../../sat-search/experiments/antichain_search.py#L16): `frontier_demands` builds, for each positive row and negative row, the set of columns where the positive signal is 1 and negative signal is 0, and removes duplicate demands and supersets (`lines 16–22, 35–42`). `hitting_number` computes the exact minimum hitting-set size recursively, returning infinity if an empty demand occurs (`lines 25–33`).

## Exact reduction construction

Take a hypergraph `H=(V,E)` with every edge of size at least two. For every vertex `v`, add a fresh private partner `v'` and the two-element edge `{v,v'}`. The resulting hypergraph has `M=2|V|` vertices/variables and is two-colorable exactly when the original is: any proper coloring extends to each partner by assigning the opposite color, while any coloring of the augmented instance restricts to a coloring of the original. This construction is stated in the follow-up note at lines 170–172.

Create a partial Boolean table on the `M` variables:

- For every `i`, label the assignment with zero set `{i}` positive (equivalently, all-one except input `i`). These are the `M` positive rows.
- For each augmented hyperedge `Z`, label the assignment whose zero set is exactly `Z` negative.
- All remaining assignments are unspecified.

The row construction is stated at `NOTES_SYNTHESIS_FOLLOWUP.md:173–176` and implemented as `single_zero(width, edges)` in [`twocolor_completion_check.py`](../../sat-search/experiments/twocolor_completion_check.py#L20): positive rows are `full ^ (1 << i)`, negative rows are `full ^ edge` (`lines 20–22`). The check artifact stores labels as a dictionary, so repeated hyperedges/rows are merged.

## Mandatory inputs and exact `κ=M`

For each variable `i`, use the positive row whose only zero is its private partner `i'` and the negative row whose zero set is `{i,i'}`. The positive row is one on `i` and the negative row is zero on `i`, while they agree on every other coordinate. Their directional distinction set is exactly `{i}`. Therefore every hitting set must contain every `i`, so `κ≥M`. Conversely, the full variable set hits all positive-negative distinction sets: for any positive zero singleton `{j}` and negative hyperedge `Z` with `|Z|≥2`, the positive-one/negative-zero distinction set is `Z\{j}` when `j∈Z`, and `Z` otherwise; it is nonempty. Thus `κ≤M` and `κ=M`. This matches the repository's explicit singleton-demand argument at `NOTES_SYNTHESIS_FOLLOWUP.md:175–176`.

The repository's `frontier_demands`/`hitting_number` routines provide executable definitions/checks of that parameter, but the general symbolic proof that these particular rows give exactly `M` is prose in the note, not a Lean artifact found in this audit. The separate width-three gadget test checks a representative mandatory-demand assertion computationally (`twocolor_completion_check.py:82–103`).

## Why the budget forces read-once structure

Every input is mandatory by the singleton distinction pairs, so any realizing circuit must contain all `M` inputs in its output cone. The note states that connectivity then forces at least `M−1` binary gates, and equality at budget `b=M−1` forces every satisfying circuit to be a read-once formula (`NOTES_SYNTHESIS_FOLLOWUP.md:176–177`). The reduction uses this as the bridge from circuit synthesis to formula structure.

This audit records the statement as written. It did not independently prove the circuit-counting lemma or check all model conventions that enter it (fan-in exactly two after simplification, output-cone trimming, treatment of constants, duplicate operands, and whether “read-once” counts input occurrences or signal uses). A proof artifact establishing that equality case was not located. Those conventions should remain attached to this implication when the reduction is cited.

## Two directions of the equivalence

**Two-coloring gives a circuit.** Given a proper two-coloring `V'=A\sqcup B`, output

```text
AND_{i in A} x_i  OR  AND_{i in B} x_i.
```

Both classes are nonempty because every partner edge has two differently colored endpoints. On the positive row with only `x_i=0`, the conjunction for the opposite class is all ones, so the output is one. Every negative row has a zero in each color class because its hyperedge is non-monochromatic; both conjunctions are therefore zero. The binary gate count is `( |A|−1 )+( |B|−1 )+1=M−1`. This direction is stated at `NOTES_SYNTHESIS_FOLLOWUP.md:179–180`.

**Circuit gives a two-coloring.** By the budget argument, a satisfying circuit is a read-once formula. Every leaf must have an OR ancestor: if a leaf had only AND ancestors, setting its variable to zero and every other variable to one would force output zero, contradicting the corresponding positive single-zero label. Consider OR gates with no OR ancestor. Their subtrees partition the leaves; color the leaves in the two child subtrees of each such OR gate with opposite colors. For a monochromatic negative zero set, one child subtree at every such OR remains all ones, so every topmost OR is true; the AND gates above these ORs then make the formula output true. This contradicts the negative label. Hence every negative hyperedge contains both colors and the coloring is proper. This direction and its path argument are stated at `NOTES_SYNTHESIS_FOLLOWUP.md:181–186`.

Together these directions give the local claim that the partial synthesis instance has a circuit within `M−1` gates iff the augmented hypergraph is two-colorable, with exact `κ=M` and zero excess/sharing allowance. Since the table has polynomially many rows, the note concludes that a polynomial-time algorithm with runtime `g(s)·poly(M,R)` for arbitrary partial tables would give a polynomial-time algorithm at `s=0`, hence `P=NP` (`lines 188–191`).

## Evidence currently recorded

The hardness argument is a theorem-style prose reduction in the note; it is not described there as experimentally proved. No reduction generator, Lean theorem, or general proof-checking artifact for the full equivalence was found in the local paths searched.

Related computational evidence concerns the *two-color formula-completion shortcut*, not the complexity reduction itself. [`twocolor_completion.py`](../../sat-search/experiments/twocolor_completion.py#L9) creates two clauses per negative zero set, requiring that its variables receive both colors (`lines 10–25`). `complete` is applicable only when the leaf set has at least two columns and every single-zero positive signature occurs (`lines 28–46`); it falls back when a coloring witness fails additional positive rows, and returns a two-conjunction OR witness otherwise (`lines 45–55`). `antichain_search.py:113–170` invokes it only in the final output-formula completion stage; an UNSAT coloring rejects the query, while an ineligible/fallback case continues to the exact existing formula completion.

The check suite [`twocolor_completion_check.py`](../../sat-search/experiments/twocolor_completion_check.py#L30) reports/asserts:

- On six leaves, it enumerates 5,504 distinct read-once truth tables, of which 3,317 accept every single-zero positive; on 200 seeded augmented hypergraphs with three partner pairs, explicit coloring, formula enumeration, and completion agree on all 200 cases, with `κ=6` throughout (`lines 31–52`).
- At width 12, partner edges alone are colorable, while adding a triangle is not; the SAT shortcut returns the matching verdict with no ordinary formula tests, and the satisfiable witness uses 11 gates and is checked against every label (`lines 54–67`).
- Extra positive rows can cause an exact fallback; a missing single-zero row makes the shortcut inapplicable (`lines 69–80`).
- A width-three clause gadget case checks 7 clauses satisfiable and 8 clauses unsatisfiable, maximum raw distinction demand size 3, and singleton minimal demands for all inputs (`lines 82–103`). This is a finite gadget check, not the general NP-hardness proof.

The note's benchmark replay reports 121 coloring exclusions among 8,326 output-formula queries across 245 completed jobs in the original ablation, and zero eligible queries in the 71-job endpoint sweep; it cautions that query counts include repeats, excludes archived timeouts, and does not estimate runtime gains (`NOTES_SYNTHESIS_FOLLOWUP.md:211–219`). Its quick reference summarizes 121 shortcut applications among 20,439 output-formula calls across 316 completed benchmark jobs (`line 1055`). These figures document applicability, not hardness-proof verification.

## Unproved local obligations recorded by this audit

- A formal proof that the circuit budget lower bound is `M−1` and that equality gives precisely a read-once formula under the repository's allowed gate conventions.
- A full structural proof that the topmost-OR child subtrees partition all leaves in every qualifying read-once formula, including the degenerate formula cases allowed by the synthesis model.
- A complete check that every monochromatic negative zero set necessarily leaves one child of every topmost OR all ones and that the remaining ancestor gates force output one.
- Formalization of both reduction directions and polynomial construction size, including duplicate hyperedges/rows and the precise encoding of the source hypergraph instance.
- A formal statement of the parameterized-complexity convention behind “para-NP-hard at `s=0`” and the `P=NP` implication. The note states the implication; this audit did not analyze external complexity-theory definitions or the cited Pitt–Valiant lemma.

No claim is made here that these obligations invalidate the repository's reduction; they identify which parts are currently supported by proof prose versus finite computational checks in the inspected local artifacts.

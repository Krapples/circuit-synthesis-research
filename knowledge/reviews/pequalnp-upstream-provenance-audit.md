# PEqualNP upstream provenance audit: circuit lemmas and SAT bridge

*Source-level audit, 2026-12-01. No Lean build, checker run, or theorem-grade change was made. “Found” means observed in a source; “open” means this audit did not establish the item.*

## Repository snapshot and provenance

**Found (historical snapshot).** At the time of this audit, `sat-search/lean/lakefile.toml` lines 11–16 declared PEqualNP as a *local path dependency* at `../../external/pequalnp-proofs-open-goat/lean` and documented commit `d9f1ea23` as its pin. The path entry in `sat-search/lean/lake-manifest.json` (lines 114–120) recorded only the path, not a Git revision. These path names identify the audited snapshot; the current Lean project is under `research/lean/`. At audit time the external checkout was clean at full commit `d9f1ea2300fb989bcc5a183cc7a06e2dfaad0859`, commit message `L-pcx-123 (#13321)`, authored 2026-11-25; its `upstream/main` ref was `61407eddc3`. The inspected relevant files had no diff between this checkout and the locally fetched `upstream/main` ref. This is a repository-state observation, not a guarantee that a fresh checkout will reproduce the same external source: the Lake manifest did not then enforce the Git commit.

The upstream project README describes Lean-checked proof submissions and says a step is accepted only if it builds under pinned Lean/Mathlib, has no `sorry`, uses only `propext`, `Classical.choice`, and `Quot.sound`, and proves the posted statement. This audit read source statements and selected proofs; it did not query or retrieve historical desk response JSON / checker logs for the specific imported declarations. The task notes report an earlier external review at abbreviated commit `d9f1ea23`; that abbreviation resolves to the full hash above.

**Paper provenance.** The upstream repository has an official human-readable note, “Lower bounds for the edge function: a readable account of ten Lean-checked statements,” dated 2026-11-24 and hosted at [pequalnp.com](https://pequalnp.com/papers/note-1.pdf). Its front matter says the corresponding Lean statements are public and checker runs are listed; it also explicitly warns that the prose is not machine-checked and “has not been read by a human mathematician” (PDF p. 1). It gives a source-level account of the support-counting dependency lemma and one-/two-gate elimination (PDF pp. 5–6), but it is a project note, not a peer-reviewed proceedings/journal paper. The note does **not** document the `fix_many` theorem or the SAT-slice lower bounds audited here. No matching paper/proceedings version for `fix_many`, L-clb-041/L037, or the local PEqualNP SAT-string lower-bound bridge was identified in this search. That is a coverage statement, not a novelty conclusion.

## Exact upstream helper statements

The source definitions are in `external/pequalnp-proofs-open-goat/lean/PEqualNP/Defs/CircuitLowerBounds.lean` (`GateOp`, `Gate`, `Circuit`, `eval`, `size`) and `Defs/MetaComplexity.lean` (`FanInTwo`, `HasCircuitSize`). The model is a topologically ordered list of gates over AND/OR/NOT, fan-in at most two for `HasCircuitSize`; all gates including NOT are counted, inputs are free. Missing wire reads default to false. `HasCircuitSize n f s` means there exists such a circuit with at most `s` gates computing `f` on every `Fin n → Bool` input.

### Two-gate elimination

At `MetaComplexity/Helpers/Parity.lean:244–249`, `gate_elim_two` assumes `f` on `n+1` inputs:

1. the last input is essential (there exists an assignment where flipping it changes `f`);
2. for each fixed value `b`, the restricted function `y ↦ f (Fin.snoc y b)` is nonconstant; and
3. `f` has a counted-NOT fan-in-two circuit of size at most `s`.

It concludes that for some `b`, that arity-`n` restriction has a circuit of size `s'` with `s' + 2 ≤ s`. This is a two-gate saving on **one** coordinate, with both one-coordinate cofactors nonconstant. `PermInputs.gate_elim_at` at `Helpers/PermInputs.lean:160 onward` transports the result to an arbitrary coordinate `p`, returning the restriction on the original arity `n+1` (therefore it ignores p). The upstream edge-function note states this elimination explicitly, with its normalization / constant-propagation proof sketch (pp. 5–6, Lemma 3.3(b)).

### Dependency / support bound

`PermInputs.dep_lower_set` (`Helpers/PermInputs.lean:118–139`) says: if every input in `T : Finset (Fin n)` is essential for `f`, then `HasCircuitSize n f s` implies `T.card ≤ s+1`. Its proof forms the support set at the output, observes that essential inputs must lie in that set, and charges at most one additional input of joint support per counted gate; the same argument is described as Lemma 3.1 in the upstream edge-function note (PDF p. 5). The set form is stronger/useful compared with only bounding the full essential support when some inputs are known irrelevant.

### Repeated fixing: `fix_many`

`PermInputs.fix_many` (`Helpers/PermInputs.lean:209–215`) is more conditional than the shorthand “fix a list L while T stays essential.” Its exact premises are:

- `T` is a nonempty finite set; `L` has no repetitions and is disjoint from `T`;
- for each position `p` in `L`, each assignment `a`, and each decomposition `L = pre ++ p :: post`, there is a witness making p pivotal while agreeing with `a` on all already-fixed `pre` coordinates;
- for each assignment `a` and each `i ∈ T`, there is a witness making i pivotal while agreeing with `a` on every coordinate in L.

Given a size-s counted-NOT fan-in-two circuit for f, it concludes `T.card + 2 * L.length ≤ s + 1`. Induction applies the single-coordinate two-gate saving at each list element and finishes with `dep_lower_set`. Nonemptiness of T is used to witness that the p-cofactor is nonconstant for either bit value; the prefix witness ensures the next p remains essential under the previous chosen restrictions. This is not a blanket statement that any k restrictions save 2k gates.

The upstream source also has an accepted synthesis application: `CircuitLowerBounds/Helpers/SatFiveMain.lean`, theorem `main`, proves for `k ≥ 4` and any fan-in-two AND/OR/NOT circuit deciding the upstream `SAT` language on length `4k+2`, that `5k+1 ≤ D.size`. It builds a list L of k marker positions, a complementary essential set T of size `3k+2`, establishes the quantified hypotheses above from SAT-string witnesses, then applies `fix_many`. The corresponding witness construction is in `CircuitLowerBounds/Helpers/SatFive.lean`; the support and parsing infrastructure is in `CircuitLowerBounds/Helpers/SatSlice.lean`. This is the local notes’ `L-clb-041`, not `PEqualNP.MetaComplexity.L041`: that latter file is a different reduction-to-partial-MCSP lemma. This identifier distinction is material.

The upstream `CircuitLowerBounds/L037.lean` states that for every `q ≥ 2`, every input bit of every length-`6q` SAT slice is essential. The local SatBridge imports exactly this declaration. This L037 is also distinct from `PEqualNP.MetaComplexity.L037`, an MCSP pseudorandom-function statement in another module.

## Local results and precise source connection

### Local free-NOT gate elimination and dependency framework

The local `research/lean/CircuitLemmas/GateElim.lean` defines a *different* circuit representation: binary AND gates on signed literals, with complement phases free and OR expressible by De Morgan; counted size is only binary AND nodes. Thus the upstream `gate_elim_two`, `fix_many`, and `dep_lower_set` are not directly applicable to these local theorems without a formal model translation and recomputation of savings. The local file implements its own bypass, restriction, dead-gate and counter lemmas. `NOTES_PEQUALNP_PROOFS.md` explicitly says not to import upstream L-meta-107 or counted-NOT elimination into the free-NOT model without proving the savings.

### XNOR conjunction lower bound: published exact-match prior art

Local `research/lean/CircuitLemmas/XnorConj.lean:353–357` proves that every local free-NOT AIG computing the conjunction of `|P|` XNORs on pairwise-disjoint inputs has at least `4|P|−1` binary gates. The proof is local and induction-based. Its theorem permits a list of arbitrary disjoint pairs among n inputs; unused input variables are allowed.

An exact established special case is Ingo Wegener, *The Complexity of Boolean Functions*, Wiley-Teubner Series in Computer Science, Wiley and B. G. Teubner, 1987, ISBN 3-519-02107-2, Theorem 3.2, p. 126 (official ECCC-hosted facsimile: [book record and PDF link](https://eccc.weizmann.ac.il/static/books/The_Complexity_of_Boolean_Functions/); readable full text also at [CiTeSeerX, p. 126](https://citeseerx.ist.psu.edu/document?doi=a9638f366893e7f10888eeae4fbc79d1976ff644&repid=rep1&type=pdf#page=137)). It defines the equality test `f^=_n(x,y)=1 iff (x_1,…,x_n)=(y_1,…,y_n)` and states `C(f^=_n)=2n−1` in the full binary basis and `C_{U2}(f^=_n)=4n−1`, where `U2=B2\{XOR,XNOR}`. Ingo Wegener is the sole author; this is a published 1987 textbook/monograph, not a journal article with a DOI. The ECCC-hosted document is a LaTeX facsimile of the 1987 book, and ECCC notes that numbered theorem items remain on the original numbered pages.

The local signed-AND gate computes precisely a U2-type binary Boolean operation after free input/output phase choices: each nondegenerate gate is `(x^{b1} ∧ y^{b2})^{b3}` for bits b1,b2,b3, the eight unate non-XOR/XNOR functions. Conversely the local gate with signed operands and signed wire outputs is one U2 gate. Subject to the usual removal of degenerate gates / constant aliases, Wegener’s full equality function is the same object as the local conjunction of q disjoint XNORs with `n=2q` active inputs, and its exact lower bound is `4q−1`. Thus the arithmetic statement is not without established matching prior art. The local theorem’s arbitrary pair indexing and allowance of extra unused inputs are extensions of the standard fixed-coordinate formulation; the formal reduction/cost-preserving correspondence is not proved in the local code by this audit.

### SatBridge

`research/lean/SatBridge/Transfer.lean:228–237` defines `transfer`: any upstream AND/OR/NOT fan-in-two circuit (NOT counted) of size `C.size` can be translated to a local free-NOT AIG with no more binary gates computing the same function. NOTs and phases become signed references; AND/OR steps add at most one binary AND gate. This is a one-way size-nonincreasing transfer and is enough to transfer a lower bound from the local model back to the upstream circuit model.

`SixBit.lean:107` proves the local exact string identity for the specified fragment. `SixQ.lean:176–205` then combines the transfer, the external `PEqualNP.CircuitLowerBounds.L037` (full support on lengths divisible by six), the restriction lower bound through local `xnorConj_restriction_lower`, and the identity. The resulting local theorem says that every external counted-NOT AND/OR/NOT fan-in-two circuit deciding `PEqualNP.Search.SAT` on length `6Q`, `Q≥2`, has size at least `8Q−3` (`sat_six_lower'`). This statement is **local SatBridge composition**, not an imported PEqualNP theorem and not the same as external L-clb-041’s `5k+1` bound at length `4k+2`. Its correctness evidence remains whatever the local notes report for that exact Lean build; this audit did not rerun the build or inspect generated axioms.

## Literature / publication findings and gaps

| Item | Source fact | Publication/provenance | Open point |
|---|---|---|---|
| `gate_elim_two`, `dep_lower_set` | Exact statements/proofs in `Parity.lean` and `PermInputs.lean`; both are described in the upstream edge-function note. | Lean project source; helper lemmas documented in a dated project note, not identified here as a peer-reviewed paper. | Check source commit and desk acceptance metadata directly if stronger statement-specific audit is needed. |
| `fix_many`, `SatFiveMain.main` / L-clb-041 | Exact theorem and SAT witness constructions in external circuit lower-bound modules. | Lean project / accepted desk-step source under snapshot d9f1ea23. No matching published paper located in this bounded search. | Desk run record/acceptance JSON and any paper draft for the SAT result were not found in the inspected checkout. |
| External L037 | Full support for SAT strings at lengths 6q, q≥2, in `CircuitLowerBounds/L037.lean`. | Lean project source under the same snapshot; not covered by the public edge-function note reviewed here. | Whether the desk has separately published this result is open. |
| `xnorConj_lower` | Local free-NOT-AIG theorem, 4q−1. | Exact equality-test theorem in Wegener 1987, Thm. 3.2, p. 126, in U2 basis. | Formal equivalence for arbitrary `P`/unused ambient inputs is not present in this note's code-level audit. |
| `SatBridge.sat_six_lower'` | Local end-to-end lower bound 8Q−3 at n=6Q. | Theorem assembled locally from PEqualNP language/support facts and local free-NOT results. No matching published statement identified. | Prove/review formal semantics bridge and source revision again before any external submission or grade change. |

Search phrases included the exact function `x ↦ ∧_i (x_i = y_i)`, “equality test U2 circuit complexity 4n−1,” “fix_many SAT 5k+1,” and the exact `gate_elim_two` / `dep_lower_set` identifiers. The public PEqualNP edge-function note and the 1987 Wegener book were the source matches found. Other web search results were excluded unless they directly supplied primary-source evidence. No claim is made that an unlocated source does not exist.

# Local proof audit: XNOR restriction and the 6Q SAT bound

*Scope: trace local Lean declarations, dependencies, and reported verification for `xnorConj_lower` and the PEqualNP SAT-string bound. This is a repository fact-finding audit, not an external prior-art review. No Lean sources were edited and no build or test was run.*

## 1. `xnorConj_lower`: exact declaration and model

The theorem is declared in [`XnorConj.lean`](../../sat-search/lean/CircuitLemmas/XnorConj.lean#L351):

```lean
theorem xnorConj_lower (n : ℕ) : ∀ (k : ℕ) (P : List (ℕ × ℕ)),
    P.length = k →
    (∀ p ∈ P, p.1 < n ∧ p.2 < n) → PairsNodup P →
    ∀ C : Circuit, C.n = n →
      (∀ x, C.eval x = xnorConj P x) →
      4 * P.length ≤ C.size + 1
```

Here `xnorConj P x` is `P.all (fun p => x p.1 == x p.2)` (`XnorConj.lean:73–82`). `PairsNodup P` says the flattened endpoint list has no duplicates, so each pair has distinct inputs and no input occurs in another pair. The result says every circuit in the local `GateElim` model for the conjunction of `|P|` pairwise-disjoint XNORs has at least `4|P|−1` binary gates.

The local model is specified in [`GateElim.lean`](../../sat-search/lean/CircuitLemmas/GateElim.lean#L1): a straight-line circuit over AND gates with two literal operands, where a literal is a constant or a wire with a complement bit (`lines 36–69`); negations are free and OR is representable by complemented operands/output. Circuit size is the number of binary AND gates (`lines 76–91`). Thus this is a free-NOT binary AIG bound, not a counted-NOT lower bound and not a theorem directly in arbitrary B2.

The proof declaration uses induction on the number of pairs and strong induction on circuit size (`XnorConj.lean:355–373`). The file's proof comments summarize the first-gate reductions, second-reader argument, three-gate cascade restriction, and literal-factor extension (`lines 1–22`); the proof body begins at line 378. This audit did not independently re-prove those steps.

The standard instance defines `stdPairs q = [(0,1),(2,3),…,(2q−2,2q−1)]` and proves

```lean
theorem xnorConj_std_lower {n q s : ℕ} (hq : 2 * q ≤ n)
    (h : Realizes n (xnorConj (stdPairs q)) s) : 4 * q ≤ s + 1
```

at `XnorConj.lean:487–523`.

## 2. Restriction transfer used by the end-to-end theorem

[`Composition.lean`](../../sat-search/lean/CircuitLemmas/Composition.lean#L16) proves `xnorConj_restriction_lower`. Its assumptions are: a nonempty list `P` of disjoint in-range pairs; a finite set `F` of in-range coordinates; a fixing assignment `b`; each coordinate in `F` is essential for `f`; and after fixing `F`, `f` equals `xnorConj P`. For any free-NOT circuit realizing `f` with size at most `s`, it concludes

```text
F.card + 4 * P.length ≤ s + 1.
```

The proof invokes `excess_restriction` and then `xnorConj_lower` (`Composition.lean:21–30`). The latter is in [`Excess.lean`](../../sat-search/lean/CircuitLemmas/Excess.lean#L4): fixing essential inputs while leaving a nonconstant restriction costs at least one binary gate per fixed input in the free-NOT AIG model (`theorem` implementation later in the file). This is a local Lean theorem, distinct from the external circuit model.

## 3. Parser/string identity for the PEqualNP language

The external checkout pinned by the local Lake configuration is `external/pequalnp-proofs-open-goat/lean` at commit `d9f1ea23` according to [`NOTES_SAT_ENCODING_BOUNDS.md`](../../sat-search/NOTES_SAT_ENCODING_BOUNDS.md#L5-L7, #L160); `lakefile.toml` uses that local path (`sat-search/lean/lakefile.toml:14–21`). The source declaration is in external `PEqualNP/Defs/Search.lean`: `encodeCNF` concatenates encoded clauses (`lines 68–72`), and

```lean
def SAT : Language Bool := {x | ∃ φ : CNF, encodeCNF φ = x ∧ Satisfiable φ}
```

at `external/pequalnp-proofs-open-goat/lean/PEqualNP/Defs/Search.lean:74–76`.

The local [`SixBit.lean`](../../sat-search/lean/SatBridge/SixBit.lean#L1) defines

```text
blk(x,y) = [1,1,x,1,0,y]
tail     = [1,1,0,1,0,0]
word(ps) = concat_{(x,y)∈ps} blk(x,y) ++ tail.
```

at lines 19–23. Its theorem is

```lean
theorem word_mem_sat (ps : List (Bool × Bool)) :
  word ps ∈ SAT ↔ ∀ p ∈ ps, p.1 = p.2
```

at lines 106–113. The “only if” branch uses the external verifier well-formedness state `wfD`: a block with unequal bits sends the parser automaton to `.dead` (`SixBit.lean:29–57`). The “if” branch constructs an explicit CNF via `build`, proves its encoding is exactly the all-good word, and uses the all-true assignment to satisfy its positive clauses (`lines 59–104`). This source-level theorem is the exact parser/string identity used by `SixQ`.

`NOTES_SAT_ENCODING_BOUNDS.md:11–15` describes the underlying format: positive/negative literal flag, variable identifier encoded least-significant-bit first with no trailing zero (`bits 0=[]`), literal terminator, and clause terminator. The six-bit proof works through the external `encodeLiteral`, `encodeCNF`, and `wfD` definitions rather than relying on a search-solver behavior.

## 4. Gate-count model transfer

The external `PEqualNP.CircuitLowerBounds.Circuit` is an ordered straight-line program: input wires first, one output wire per gate, missing wire indices read false, and gate inputs may repeat (`external/.../Defs/CircuitLowerBounds.lean:12–16, 44–68`). Its primitive operations include AND, OR, NOT, MOD, and MAJ (`lines 23–42`). The `SIZE` model restricts gates to AND/OR/NOT of fan-in at most two and counts all gates, including NOT (`lines 85–91`).

The bridge theorem [`Transfer.lean`](../../sat-search/lean/SatBridge/Transfer.lean#L225) assumes precisely that per-gate restriction (`Ok`, lines 37–41). It maps external wires to local signed literals (`opRef`, lines 17–18); binary AND adds one local gate, binary OR adds one local AND with complemented inputs and complemented output, while constants, unary AND/OR, NOT, missing wires, and other cases are represented by literals/constants without a binary gate (`step`, lines 22–35). The invariant and fold proofs show evaluation is preserved and translated binary gate count is at most external total size (`lines 46–49, 141–198, 225–236`). `transfer` concludes `Realizes n (fun x => C.eval (List.ofFn … x)) C.size` (`lines 225–236`).

Consequently, a lower bound for every local free-NOT AIG implies the same numerical lower bound on the external counted AND/OR/NOT size: the bridge outputs a local circuit with binary size no larger than the external gate count. The reverse transfer is not claimed. The local note explicitly states the basis direction at `NOTES_SAT_ENCODING_BOUNDS.md:16–22, 133`.

## 5. Exact 6Q theorem and proof chain

In [`SixQ.lean`](../../sat-search/lean/SatBridge/SixQ.lean#L174), the declaration is:

```lean
theorem sat_six_lower (q : ℕ) (hq : 1 ≤ q)
    (D : PEqualNP.CircuitLowerBounds.Circuit)
    (hD : ∀ g ∈ D.gates,
      g.op ∈ {and, or, not} ∧ g.inputs.length ≤ 2)
    (hdec : D.Decides SAT (6 * (q + 1))) :
    8 * q + 5 ≤ D.size
```

`q≥1`, so the input length is at least 12. The paper-style parameter is `Q=q+1`, giving `Q≥2`, `n=6Q`, and `D.size≥8Q−3`.

The proof fixes coordinates `0,1,3,4` in each 6-bit block and all six tail positions. `fixedF q` has `4q+6` entries (`SixQ.lean:25–64`); `fixedB` fixes the blocks to `1 1 · 1 0 ·` and tail `110100` (`lines 66–68`). The remaining free coordinates are exactly the pairs `(6j+2,6j+5)` (`pairs`, lines 117–130). `restricted_word` proves the restricted input list is `word ((range q).map (fun j => (y(6j+2),y(6j+5))))` (`lines 99–115`). Combining `hdec`, `restricted_word`, `word_mem_sat`, and `xnorConj_pairs` establishes the restricted function is the conjunction of those `q` XNORs (`sat_six_lower`, lines 184–189).

The external theorem `PEqualNP.CircuitLowerBounds.L037` supplies full support at lengths `6q` for `q≥2`: every coordinate has a witness string whose membership changes when that coordinate flips (`external/.../CircuitLowerBounds/L037.lean:3–7`). `essential_of_L037` transfers those witnesses to the Boolean-function representation and proves every fixed coordinate is essential (`SixQ.lean:137–170`). The restriction theorem then yields

```text
|F| + 4q − 1 = (4q+6)+4q−1 = 8q+5 ≤ D.size.
```

This arithmetic is performed in `SixQ.lean:195–198`. The wrapper `sat_six_lower'` states `Q≥2` and `8Q≤D.size+3` (`lines 200–208`). `sat_not_size_133` is an additional corollary about a SIZE class, using that bound (`lines 210–217`); it is separate from the requested pointwise 6Q circuit bound.

## 6. Build, axiom, and status as locally reported

[`NOTES_SAT_ENCODING_BOUNDS.md`](../../sat-search/NOTES_SAT_ENCODING_BOUNDS.md#L160) records that on 2026-11-26:

- `lake build` passed with 18,268 jobs, including `Robust.lean` and `BlockProduct.lean`.
- `lake build SatBridge` passed with 18,471 jobs.
- `SatBridgeAxioms.lean` reported only `propext`, `Classical.choice`, and `Quot.sound` for the reported SatBridge theorem set; `AxiomsCheck.lean` reported the same three standard axioms for the local circuit theorems.
- The note states there is no `sorry` and no `native_decide` in the new files.
- `SatBridge` is not a default target; it requires the external checkout and same Mathlib revision. The Lake toolchain is `leanprover/lean4:v4.36.0` (`lean-toolchain`), and the local manifest pins Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`; `lakefile.toml:4–18`).

The `#print axioms` source commands are in [`SatBridgeAxioms.lean`](../../sat-search/lean/SatBridgeAxioms.lean#L1) for `transfer`, `word_mem_sat`, `sat_six_lower`, `sat_six_lower'`, and other bridge theorems, and [`AxiomsCheck.lean`](../../sat-search/lean/AxiomsCheck.lean#L1) for `xnorConj_lower`, `xnorConj_std_lower`, and `xnorConj_restriction_lower`. This audit records the historical build/output status from the note; it did not rebuild the targets or inspect generated stdout.

The note lists formalization gaps outside this theorem: full support for even lengths not divisible by six and tail cases `6k+2`, `6k+4` remain open in the broader all-even bound (`NOTES_SAT_ENCODING_BOUNDS.md:165–173`). The separate 6Q theorem itself is marked done/formally checked in the same status record. This file does not assess external novelty or compare the result with published lower bounds.

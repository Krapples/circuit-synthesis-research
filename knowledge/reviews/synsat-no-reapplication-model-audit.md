# SynSat full no-reapplication: model and rewrite audit

**Scope.** Facts and a direct Boolean derivation for the opt-in `full_no_reapplication` clauses. This is not a build, runtime test, or regrading of repository evidence. No source files or option defaults were changed.

## Exact local model and option scope

- The gate operation semantics are `op 0 = a ∧ b`, `op 1 = a ∧ ¬b`, `op 2 = ¬a ∧ b`, and `op 3 = a ∨ b` ([synthesis.cpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.cpp:103)). Each gate selects two distinct earlier wire IDs and one of these four operations. In particular, internal complemented edges are not an independent selector: input phase is encoded by the operation. The result decoder/evaluator accepts an independently inverted final output; the SAT encoding comments “The output inverter is free” ([synthesis.cpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.cpp:1702); result fields in `synthesis.hpp`).
- The common encoding imposes topological gate order and, by default, `all_steps_used`: every gate before the last must be read by a later gate ([synthesis.cpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.cpp:987), [synthesis.hpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.hpp:70)). The last gate supplies the output wire, subject to the free output phase.
- `basic_no_reapplication` is on by default and `full_no_reapplication` is off by default ([synthesis.hpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.hpp:77)). The builder chooses the full constraint instead of the basic one when the full option is enabled ([synthesis.cpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.cpp:1027)).
- The basic rule is only adjacent AND-after-AND / OR-after-OR absorption. Its code comment and clauses are at [synthesis.cpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.cpp:1554).
- The full rule applies to any later gate index and any operation pair: if later gate inputs are `{g, a}` where `g` was formed from `{a,b}`, it forbids that pair of selected fanin pairs, without inspecting operations ([synthesis.cpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.cpp:1590)). The code comment describes a rewiring to earlier fanins “without increasing size.”
- This restriction is only allowed in increasing `minimum_aig` search; the exact-budget API rejects it ([synthesis.cpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.cpp:2406)). This matters: the local justification is a minimum-size normal-form argument, not a claim preserving every exact-size encoding or arbitrary prefix.
- The audited `symvar` proof compatibility explicitly excludes `full_no_reapplication` ([synthesis.cpp](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/sat-search/native/experimental_cdcl/synthesis.cpp:30)); a proof-mode combination depending on that symmetry proof must not treat this option as covered by the existing `symvar` argument. The monotone-scope guard's stated allowed options are documented at lines 2431–2446; it does not explicitly reject this flag, so the local monotone/full combination's intended support should be confirmed in the caller/CLI before relying on it.

## Independent composition check

Let `a,b` be the earlier gate's ordered input wire values; `g=f(a,b)` is its output, where `f` is one of the four supported operations. Since `a` and `b` are earlier than `g`, the later selected pair is ordered `(a,g)` when it reuses the first earlier input, or `(b,g)` when it reuses the second. The later operation is any supported `F`. Direct composition gives the following exhaustive values when the reused input is `a`:

| Earlier `f(a,b)` | `F=AND(a,g)` | `F=ANDNOT(a,g)` | `F=NOTAND(a,g)` | `F=OR(a,g)` |
|---|---|---|---|---|
| `a∧b` | `a∧b` | `a∧¬b` | `0` | `a` |
| `a∧¬b` | `a∧¬b` | `a∧b` | `0` | `a` |
| `¬a∧b` | `0` | `a` | `¬a∧b` | `a` |
| `a∨b` | `a` | `0` | `¬a∧b` | `a∨b` |

For reuse of `b`, swap the roles of `a,b` and correspondingly swap `ANDNOT`/`NOTAND`; the outcomes are again either one of the four supported binary operations on the original pair, the projection `b`, or constant zero. No composition yields a complemented projection or constant one. This is because the inner and outer operations are limited to the four exact functions above; it would not follow just from an unrestricted “binary gate” label.

### Consequence under minimum-search semantics

For a composed result equal to a supported operation on `(a,b)`, replace only the later gate's selected pair/operation with that implementation. Its output value remains identical, so every downstream fanout and an output use are preserved; the gate count is unchanged, and the forbidden reapplication pattern disappears. This argument does not require `g` to have a unique reader.

For result `a`/`b` or `0`, remove the later gate and substitute the projection or constant through its consumers (or select it directly as the final output, with the existing output phase). Under this four-operation basis, substituting constant zero into a downstream gate yields zero or its other input, never a complemented input; recursively simplify that cone without adding gates. Projection substitution likewise only redirects wire references. If the later gate is the output, redirect the output directly. These rewrites use fewer gates, so they preserve the minimum found by an increasing budget search, but do not preserve an exact-gate-count witness. They also rely on the ordinary DAG interpretation in which all uses of a deleted wire can be redirected.

**Derived verdict:** on the operation set and minimum-search contract above, the forbidden topology has a same-or-smaller-size equivalent for every operation assignment. Thus the gate-pair clause is mathematically plausible as a minimum-search restriction, including when `g` has additional readers; in that case the binary-operation branch rewires only the later reader and leaves `g` and its other uses intact. For the projection/zero branches, the later gate itself is removed. The rule is not a literal gate-elimination theorem in every case: often it is a same-size fanin rewrite.

## Remaining proof obligations / caveats

1. The table is a direct semantic derivation for the four-operation encoding. The source also has `truth_table_operators`: its 3-bit operation encoding fixes the `(0,0)` truth-table entry to zero and represents the remaining three entries (lines 893–909, 1680–1688). That function family is closed under composition, and any composed function still has value zero at `(0,0)`, so direct rewiring to the original pair remains representable. The full clause itself is topology-only. This extension is derived from the encoded truth-table constraint, not separately formalized.
2. A formal minimum-search completeness proof should state whether outputs may be redirected to arbitrary earlier wires and whether all downstream references are rewritten when eliminating a projection/constant gate. The result structure supports output-node and output-inversion fields, but this report did not audit every decode/reindex path.
3. The public exact-budget function rejects the full flag, as expected for a rule justified by deleting a gate. Any other API or experimental path that treats it as an exact-size pruning needs its own preservation argument.
4. `full_no_reapplication` is outside the documented `symvar` proof scope. Do not combine it with a symmetry proof whose statement assumes the default breaks unless a separate compatibility proof exists.
5. The monotone guard permits only listed options and does not mention `full_no_reapplication` explicitly. The conjunction of monotone and full no-reapplication is not established by this scan; check option parsing / call paths and document its intended status.

## Relation to arbitrary-B2 Boolean-chain rule (context only)

The local exact-synthesis literature summary [exact-synthesis-reference-encodings.md](/C:/Users/Carson/Documents/PNP/circuit-synthesis-research/knowledge/papers/exact-synthesis-reference-encodings.md) discusses arbitrary two-input Boolean-chain encodings and reapplication elimination. That rule can replace a composition by an arbitrary binary Boolean function in a chain model. SynSat's audited operation menu is narrower (four functions), but the specific shared-input compositions above happen to close into those four functions, a projection, or zero. Therefore the local derivation is a specialized closure argument for this SynSat model; it should not be presented as an unrestricted arbitrary-B2 theorem or transferred to a basis with different operators without recomputing the composition table.

**Evidence label:** repository facts are code comments/definitions with paths above. The composition table and derived minimum-preservation verdict are independent Boolean reasoning in this report, not machine-checked and not a change to any repository evidence grade. No external source was added; the context reference is to the existing local review only.

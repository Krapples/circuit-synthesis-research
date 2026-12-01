# Sol-reviewed solver additions catalog corrections

This addendum applies Sol's soundness review to the pasted 30-item solver-additions catalog. It tightens claims and scopes without upgrading evidence grades. The original attachment is not edited; use these amendments when circulating or integrating that catalog.

## Replacement wording and scope fixes

### Items 1–3: support and component bounds

State the binary-gate model explicitly: each paid gate has fan-in at most two, and any free or unary operations are handled under the theorem's stated model. For a single output with (m) essential inputs, at least (m-1) paid binary gates are needed. For (r) designated outputs, the union (U) of their essential inputs gives the bound (|U|-r); count distinct output wires and shared gates correctly, and do not count duplicate output designations as distinct useful outputs without stating that convention. The dependency-cone form counts each gate in the union of the designated output cones once.

For partial-care targets, an essential-input witness must be a pair of cared assignments differing only on that input and giving different values for the same output. The component-hypergraph argument applies to the witnesses' support hypergraph under the same binary-gate cost model. Preserve the existing qualification that the native component-bound implementation and small-sample benchmark require their own evidence audit before default enablement.

### Items 4 and 6: cofactor and gate-elimination bounds

Replace “combine the cost of the restriction with lower bounds on that cofactor” with: “Combine a restriction with a cofactor lower bound only after proving the exact gate-count identity and the net saving for the chosen basis. For multiple restrictions, establish the combined saving in one reduction or account for distinct saved gates without double-counting. Nonconstancy is required only for elimination lemmas whose proof assumes it; constant cofactors require their own applicable reduction.”

Tie every first-gate or recursive elimination rule to its exact target family, circuit model, search semantics, and prefix assumptions. A checked generic deletion lemma does not prove that a particular target has a deletable gate.

### Item 5: signed-region lower bound

Change “settled 53 budgets analytically” to “the provisional signed-region procedure reported exclusions for 53 budgets in the recorded benchmark; treat them as provisional until the audit certifies the rule and its exact scope.” State the exact basis, paid-gate currency, complete-function semantics, and prefix coverage beside every reported bound. Do not present an excluded budget as a certified lower bound while its audit is open.

### Items 7, 9, and 10: family and parameter scope

For graph and terminal decompositions, name the exact graph family, model, and sweep coverage; the current evidence is not a general Boolean lower-bound procedure.

For the low-excess ladder, define excess and the measured/tested target scope separately at each rung. Do not imply that the finite sample proves all cases in a rung unless its classification is exhaustive.

For cotree or skeleton NOT optimization, distinguish minimum NOT placement within a fixed skeleton from global counted-NOT optimality over all circuit skeletons. State which result is formally verified and which is finite computational evidence.

### Items 8 and 12: module contraction, peeling, and partial care

For complete functions, an AND/OR contraction must establish that the aggregate input is essential and that the neutral restriction preserves the claimed cost identity in the selected basis; track polarity and NOT cost separately. Apply canalizing peeling only under its proved hypotheses.

For partial functions, agreement on cared rows after merging a pair proves only that the quotient is well-defined. An exact cost reduction additionally needs a restriction preserving the quotient obligations or another lower-bound argument. Example: if care enforces (x=y), the partial target (x\land y) is implemented by the wire (x) at zero gate cost, so adding an AND back to its quotient does not provide a matching lower bound. Keep partial reductions marked computationally tested unless formally proved.

### Items 13–17: certificate and regional methods

For item 13, require a complete monotone target and the full eligible minimal-zero-certificate family used by the prescreen. Report the measured candidate-subset count and benchmark manifest; do not generalize to arbitrary functions.

For item 14, say that ordinary rank lower-bounds the number of ports only under an appropriate rank-one decomposition over the stated field. An overlapping Boolean rectangle cover alone is insufficient. Keep rank, clique, and exact-partition costs separately selectable, and retain the negative benchmark result for stronger levels.

For items 15–16, name the eligible region and certificate hypotheses and state what quantity the refinement bounds. Record implementation presence separately from measured benefit.

For item 17, define (e), (r), and the decomposition precisely. If there are (r+1) full binary trees and (B=m-1+e) paid binary gates, then the total number of leaves is (B+r+1=m+e+r). After reserving one occurrence of each essential primary input, the remaining (e+r) leaves are available for both duplicate primary-input occurrences and ports. Do not call (r) “repeated reads” or infer (r+1) trees without proving that the decomposition produces exactly that structure. The certificate version retains its complete-monotone-certificate hypotheses.

### Items 18–20: regional completion and portfolios

Separate search order from pruning/elimination. Row quotienting must preserve every original cared obligation; lazy row generation must validate a proposed witness on all cared rows before accepting it. A root portfolio certifies UNSAT only when its branches cover every admissible root and all required branches are refuted. Report each tool's exact dispatch scope, sample, and comparator; keep the mixed portfolio result and other negative results visible.

### Items 21–25 and 28: encoding rules and search constraints

Keep item 21 as a roadmap; identify the concrete option, exact encoding, and proof status under items 22–25. Compare whole increasing-budget runs when assessing incremental reuse.

For item 22, state the minimum-preservation argument precisely: if every function with a circuit has a minimum representative surviving the restriction at its own size, UNSAT at exactly (k) excludes an optimum of size (k). It excludes an optimum of at most (k) only when all smaller budgets are also ruled out, or when an at-most-(k) encoding preserves representatives for every included size. A pinned-prefix claim needs a prefix-preserving proof. Do not interpret a single fixed-size UNSAT as a general at-most bound.

For item 23, distinguish the elementary cap on distinct binary reader gates—which can hold whenever restricting the input deletes each such gate at no replacement cost—from the stronger absorbing-reader cap. State the lower-bound oracle, all-steps-used/no-reapplication conditions, and minimum-search semantics required by the stronger form.

For item 24, prove joint compatibility of symmetry constraints and preservation of the care set, labels, gate model, and any pinned prefix. A rule proved independently is not automatically compatible with the rest of the encoding.

For items 25 and 28, retain clauses across budgets or CEGAR additions only when the current retained formula entails them under the stated assumptions. A guard literal is not itself a soundness proof. Measure frontend and solver effects separately.

### Items 26–30: adequacy, evidence, and interfaces

For item 26, state miter directions explicitly. For UNSAT to certify equivalence, every genuine counterexample must extend to a satisfying assignment of the miter. Every reported SAT counterexample must decode to a real disagreement or be replayed against the original functions. For partial synthesis, compare only cared rows while retaining exact target semantics.

For item 27, preserve the distinction between solver verdicts, checked witnesses, checked certificates, and formal proofs. A proof artifact is evidence only after its hash, exact CNF, and independent checker result are linked.

For item 29, compare identical CNFs when isolating the backend and compare matched row sequences or complete runs when isolating the frontend. Do not infer a CDCL cause from a comparison using different CNFs.

For item 30, the dispatcher may take the maximum only among lower bounds proved for the same target semantics, basis, paid resources, and budget assumptions. Return the evidence grade and rejecting-rule explanation with each bound.

## Evidence status required before stronger claims

The catalog remains **OPEN** as an evidence document. Before changing any “implemented,” “Lean-verified,” or benchmark statement to a stronger status, attach:

1. The exact theorem name, imports/dependency path, Lean command, and axiom/`sorryAx` audit.
2. The code entry point and option that exercise the rule, plus the conditions that guard it.
3. The benchmark manifest, target scope, cap/seeds, comparator configuration, and independently checked witnesses or certificates relevant to the claim.
4. For the 36 component-bound exclusions, whether they are incremental over prior prescreens; for the signed-region 53, the individual provisional versus certified status of each exclusion.

These requirements do not invalidate the catalog's findings; they prevent repository presence, finite experiments, and formal verification from being conflated.

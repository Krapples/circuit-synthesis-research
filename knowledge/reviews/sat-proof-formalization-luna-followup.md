# SAT proof formalization follow-up: integrated Lean LRAT, SR/LSR, and Isabelle LRUP

**Review date:** 2026-12-01
**Role:** Luna bounded literature batch
**Scope:** proof-producing SAT checking and formalization methods that may transfer to SynSat/PEqualNP. This is a source-level literature and repository review; no local Lean/Isabelle build, certificate replay, or repository test was run. It supplements (and does not revise) `knowledge/topics/sat-proof-formalization.md`, `proof-producing-sat-certificate-systems.md`, and `formalization-proof-replay-prior-art.md`.

## Bottom line

Three useful implementation patterns are now documented with primary-source evidence:

1. Lean's former LeanSAT package was merged into Lean 4 core as `Std.Tactic.BVDecide`; its pipeline verifies the bit-blaster, AIG-to-CNF translation, and imported LRAT proof before chaining the result to the original proposition. The public repository explicitly exposes a debug option that skips kernel certificate checking, so that option must never be enabled for evidence. The current Mathlib `lrat_proof` interface can import CNF/LRAT strings or files and produce a normal Lean theorem, but the formula-to-circuit adequacy theorem remains application code.
2. Codel–Avigad–Heule's FMCAD 2024 paper gives the first Lean-verified LSR checker for substitution redundancy (SR), a stronger clausal proof system that can compactly express symmetry-breaking transformations. Its exact theorem is stateful: under a `models R F C` invariant, an accepted `checkLine` step establishes `eqsat F (F ∧ C)`. This is checker soundness, not a theorem that a particular SynSat symmetry breaker preserves all target circuits. The implementation is open source (`FormalSAT/trestle`), but no source commit/build was audited here.
3. Lammich's `lrat_isa` is a separate Isabelle/HOL formalization whose generated LLVM checker is verified down to a DIMACS grammar and exported implementation. The repository states Isabelle-2024 as the build environment and exposes a final correctness theorem. This gives an independently implemented checker useful for cross-checking local artifacts, while retaining the exact parser/formula identity and exported-code trust obligations.

## 1. Lean core LRAT path: LeanSAT → `Std.Tactic.BVDecide`

### Primary source and provenance

The primary source reviewed was the official `leanprover/leansat` repository README (archived 2024-08-29) and the current Lean/Mathlib API documentation for `Mathlib.Tactic.Sat.FromLRAT`. LeanSAT's README says the package is deprecated because it was merged into Lean 4 core as `Std.Tactic.BVDecide` in the `lean4:nightly-2024-08-29` release. Repository URL: <https://github.com/leanprover/leansat>. Current API documentation: <https://leanprover.github.io/hex/docs/Mathlib/Tactic/Sat/FromLRAT.html>. The documentation was read at the exact pages containing the pipeline and `lrat_proof` contract; neither repository was cloned or built in this batch.

### Exact system and theorem/trust boundary

The README describes an eight-stage `bv_decide` pipeline: negate/reify the goal; verified bit-blast to an AIG; verified AIG-to-CNF translation; invoke CaDiCal for an LRAT refutation; use an LRAT checker with a Lean soundness proof; and chain the proof back to the original goal. The `bv_check` mode reads a supplied LRAT file rather than calling a solver. This distinction is valuable for archival proof packets: solver invocation is not needed to replay an already generated certificate.

The README also documents `debug.skipKernelTC`: setting it disables actual LRAT proof checking and therefore trusts the solver. That setting is an explicit negative control, not admissible evidence. A reproducibility record should capture it as false or absent, along with the Lean toolchain and checker source revision.

The current `Mathlib.Tactic.Sat.FromLRAT` documentation gives the lower-level interface: `lrat_proof` takes a theorem name, a DIMACS-like CNF string (or `include_str` file), and an LRAT string/file, and emits an ordinary propositional theorem. The generated theorem is about the reified propositions represented by that exact CNF. The documentation states that Lean's kernel can expose the checked result as a standard theorem; it does not claim that a separately generated circuit encoding is faithful.

Important parsing boundary: Lean's `Sat.Literal` indexes variables internally from zero while DIMACS input uses nonzero signed integers; the API documents this conversion and assumes input integers are nonzero. A SynSat importer must pin this index conversion and reject malformed DIMACS rather than silently normalize it. Formula bytes, proof bytes, and their hashes should be archived separately from the theorem source.

### Applicability to SynSat/PEqualNP

The direct opportunity is a small end-to-end milestone: define one bounded gate-count row in Lean, generate its exact CNF, prove the one-way implication “every legal target circuit (or every violating counterexample) induces a CNF model,” and import one LRAT proof through `lrat_proof`/`Std.Tactic.BVDecide`. This is weaker than a complete synthesis theorem but tests the entire bridge. The AIG/CNF pipeline may be reusable only for a matching Boolean/AIG circuit model; it does not automatically preserve counted-NOT, free-NOT, partial-promise semantics, multiple outputs, topology partitions, or SynSat's gate budget.

## 2. Verified Substitution Redundancy (SR) and LSR in Lean

### Source metadata and review level

Cayden R. Codel, Jeremy Avigad, and Marijn J. H. Heule, “Verified Substitution Redundancy Checking,” *Proceedings of the 24th Conference on Formal Methods in Computer-Aided Design (FMCAD 2024)*, pp. 186–196, TU Wien Academic Press, October 2024, DOI [10.34727/2024/isbn.978-3-85448-065-5_24](https://doi.org/10.34727/2024/isbn.978-3-85448-065-5_24). The open version and full text were reviewed, including §§II, V–VIII and the stated theorem shape. Source repositories named by the paper are `FormalSAT/trestle` (verified Lean LSR checker), `ccodel/dsr-trim` (hint generation/checking), and `marijnheule/sr2drat` (DSR-to-DRAT conversion). The paper is peer-reviewed conference work. The repositories and their current commits were not cloned or built in this batch.

### Exact proof system and formal theorem

SR (substitution redundancy) generalizes PR and RAT by allowing a substitution mapping variables to literals or truth values. The paper introduces DSR (basic proof steps) and LSR (DSR plus unit-propagation hints). It reports that SR can express some symmetry-breaking arguments with linearly many proof lines where no linear PR/RAT proof is known, and that its benchmarks' SR proofs averaged 0.4% as many lines as RAT transformations. These are proof-size/benchmark claims, not a universal complexity theorem.

The Lean checker is not presented as an informal “accepted trace implies UNSAT” slogan only. The paper gives the stateful correctness contract. In the idealized form, acceptance of a line `C` should establish `eqsat F (F ∧ C)`. The actual theorem is equivalent but carries an implementation state and invariant:

```text
theorem checkLine_ok :
  models R F C →
  checkLine ⟨R, τ, σ⟩ line = .ok S →
  eqsat F (F ∧ C)
```

Here `R` is the range-array CNF structure, `τ` a persistent partial assignment, and `σ` a persistent substitution. The paper says the checker and supporting data-structure theorems total about 8k lines and took four person-months. The `models R F C` premise is crucial: the implementation's efficient state representation is sound only under its representation invariant. A final refutation additionally needs the database transition/refutation theorem, not merely one accepted line.

Trust boundary: the formal soundness proof is in Lean, but the paper does not make the external SAT solver, DSR-to-LSR hint generator, or parser part of the theorem. The paper's verified component is the Lean LSR checker; unverified tools can generate hints, but a bad hint should cause rejection, not establish a false theorem. The actual theorem generated by the Lean project, its imported axioms, and any native compilation path require a source/build audit before grading as locally verified.

### Applicability and limitation for SynSat

SR is potentially relevant if SynSat introduces symmetry-breaking or substitution-style preprocessing whose proof logs are much smaller than RAT/LRAT logs. It is not a sound pruning rule merely because SR can certify a CNF transformation: the local theorem must prove that the transformed CNF is equisatisfiable with the exact circuit encoding and that every retained representative covers a legal circuit. For a lower-bound exclusion, a one-way circuit-to-CNF model implication plus a checked SR refutation is sufficient; for witness extraction or an exact optimum, the reverse direction and decoding obligations return. Since no current SynSat solver was identified as emitting SR, this is an infrastructure opportunity, not an immediate replacement for LRAT.

## 3. Isabelle/HOL and LLVM: `lrat_isa`

### Source metadata and review level

Peter Lammich, “A Fast and Verified UNSAT Certificate Checker,” public source repository `lammich/lrat_isa`, <https://github.com/lammich/lrat_isa>. The repository README and linked formal-theory index were reviewed. It identifies the artifact as an Isabelle/HOL checker for LRUP certificates, formally verified down to LLVM code, and requires Isabelle-2024 for theory checking. The repository gives build commands (`make`, `make check_thys`) and an example invocation, but this batch did not execute them. The related peer-reviewed GRAT/LRAT work is already covered in the existing repository reviews; this entry focuses on the independently exposed Isabelle/LLVM artifact and its exact source boundary.

### Exact system and trust boundary

`lrat_isa` checks an LRUP certificate against a DIMACS CNF and prints `s VERIFIED UNSAT` on success. The README states that verification is with respect to a grammar of DIMACS CNF and down to the LLVM implementation. The linked theories separate: an unambiguous DIMACS grammar, CNF satisfiability semantics, an abstract checker transition relation and correctness theorem, unit checking, concrete checker states, and the generated-code/final-correctness theory. This decomposition is useful because it makes parser identity and checker semantics inspectable rather than hiding them in a wrapper.

The exact conclusion is still conditional on the supplied parsed CNF and accepted LRUP trace. It is not a theorem that an arbitrary text file was intended to encode the SynSat circuit problem, nor that a separately generated CNF is complete for all legal circuits. The exported LLVM executable adds the usual compiler/runtime and I/O boundary; the formal development's guarantee is strongest when the generated artifact, parser grammar, and checked theory revision are pinned together. The README's stated Isabelle version is a reproducibility dependency, not a mathematical assumption.

### Applicability to SynSat/PEqualNP

Use `lrat_isa` as an independent checker for a selected SynSat LRUP/LRAT packet, complementing Lean-based checking and helping detect parser or implementation mismatches. Record whether the traces are genuinely LRUP-compatible and preserve exact CNF/proof hashes. A disagreement is diagnostic, not automatically evidence of an invalid proof: first compare format semantics, deletions, indexing, and parser normalization. The checker cannot discharge PEqualNP's model-transfer theorem, counted/free-NOT cost correspondence, or topology coverage.

## Cross-source synthesis: recommended trust ledger

For a future bounded SynSat theorem, record the following separately:

| Layer | Evidence to archive | What it proves | What remains open |
|---|---|---|---|
| Encoding | Lean definition/source revision, CNF bytes/hash, model and gate-count theorem | Legal circuit/violation maps to a model in the exact direction used | Completeness, witness decoding, topology/symmetry coverage |
| Certificate | LRAT/LRUP/LSR bytes/hash and checker revision | Exact supplied CNF has no satisfying assignment (or each checked redundancy preserves equisatisfiability) | Encoding intent and application semantics |
| Replay | Lean/Isabelle toolchain, imports, `#print axioms`/theory session, native/debug flags | The formal checker theorem is instantiated under its documented trust base | Unchecked compiler/parser wrappers and external generators |
| Semantic conclusion | Explicit bridge theorem composing the prior rows | No target circuit exists in the stated model/budget | Any stronger basis, fan-in, NOT-cost, or unbounded claim |

The most economical next experiment is not a stronger solver run. It is one tiny Lean-defined circuit CNF, one archived certificate, and one independently replayed checker result, with the encoding implication written as a named theorem. SR/LSR should be considered only after measuring that ordinary LRAT proof size or symmetry preprocessing is the bottleneck.

## Evidence gaps and unavailable checks

- No LeanSAT, current Lean core, Mathlib, Trestle, or `lrat_isa` source revision was cloned or built; repository claims above are source/readme claims with links, not local build results.
- No `#print axioms` result was obtained for `FormalSAT/trestle`, `Std.Tactic.BVDecide`, or a current Mathlib `lrat_proof` invocation.
- No SynSat solver was found in the reviewed sources to emit SR/LSR directly; integration feasibility and proof-size benefit remain open.
- The source papers establish checker-level soundness contracts, not the repository's circuit-encoding adequacy. Any transfer to PEqualNP must preserve the pinned basis, fan-in, NOT accounting, partial/complete semantics, output convention, and gate budget.

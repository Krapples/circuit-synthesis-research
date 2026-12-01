# Provenance audit: Lean circuit-complexity projects

**Audit date:** 2026-12-01. **Scope:** source-level provenance for Saint Wesonga's PARITY formalization and the Empirical Circuit Complexity project, checked against [`knowledge/papers/lean-formalization.md`](../papers/lean-formalization.md). No builds or tests were run, as requested. The source note is the prior audit record; this document distinguishes facts independently rechecked in this pass from claims retained from that record.

## Findings

| Project | Pin and toolchain | Source-level theorem / gaps | Publication and correctness status |
|---|---|---|---|
| Wesonga, *Formalizing PARITY Circuit Lower Bounds in Lean* | arXiv identifies Saint Wesonga, submitted 2026-09-21, v1 only. The source note pins `formalcs/circuit-complexity` at `8b1a1afd4a816edb0ed0716f20ec739ab2c033d9`, Lean 4.33.1; `git ls-remote` independently confirmed that SHA is current `main` at audit time. | Note identifies `Circuits.CircuitParityLowerBounds.circuit_parity_size_lower_bound_root_sharp` in `Parity/CircuitParityLowerBoundsSharp.lean`. Its report of whole-tree search over 153 Lean files found no `sorry`, `admit`, or top-level `axiom`. Source file includes a `#print axioms` command, but without running Lean this is not an axiom-closure result. | arXiv is the only publication record confirmed: [arXiv:2609.24188](https://arxiv.org/abs/2609.24188), DOI [10.48550/arXiv.2609.24188](https://doi.org/10.48550/arXiv.2609.24188). Submission history shows v1 on 2026-09-21 and no later version in the record. No journal/conference publication established. Paper and repository report formalization/checking, but no independent build here. |
| Schlesinger, *Empirical Circuit Complexity* | Source note pins `SamuelSchlesinger/empirical-circuit-complexity` at `a8c63aa4fa893555bb34d949ebc9ca6f25738903`, Lean 4.28.0 and no external dependencies; `git ls-remote` independently confirmed the SHA as current `main`. | Source note reports 14 `.lean` files and five literal `sorry`s in `Size3/Proofs0.lean` (lines 763–764, 818, 926–927). It read `Circuits/Basic.lean`, which defines the circuit datatype and exact-minimum theorem contract. The dependency closure from those holes to generated statements is not mapped, so claims depending on those declarations remain open. | GitHub README points to `paper/main.pdf`, and describes the finite exact-size project and its circuit model. Author, paper date/version, DOI, and publication venue were not established from available bibliographic metadata. No publication status should be inferred from repository presence. A full source-tree search is reported by the prior note, not rerun here; no build or proof-check claim is made. |

## Evidence notes and limits

### Wesonga

The arXiv primary record gives title, author, category, submission date, identifier, and current version history. It lists only v1 dated 21 September 2026; this supports “arXiv preprint, no later arXiv revision located,” but does not establish that the work has never appeared elsewhere. Its abstract states the fixed-depth PARITY formula/DAG lower bounds and the Lean 4.33.1 + Mathlib 4.33.1 environment. The source note's full-text review gives the quantitative theorem details and paper section/page-equivalent HTML line references; this provenance audit does not repeat the proof review.

The project SHA's reachability was checked via Git's advertised `main` ref, not by a fresh clone or checkout in this pass. The existing source note records the source-tree scan. A `#print axioms` command present in a file proves only that the project has an intended diagnostic; its printed output, imported axioms, and actual target closure require executing Lean. The README's build instructions and arXiv's “checked with” statement are author-reported status, not independent reproduction.

### Empirical Circuit Complexity

The project's current README is a primary source for its model and proof contract: fan-in-two AND DAGs, zero-cost wire negations, AND-gate size, and one-gate constants. It says the generated theorem target consists of a witness at size `k` and exclusion of every smaller size, with NPN symmetry reduction. These are project statements. The source note supplies the exact commit, toolchain, file count, hole locations, and core datatype review. The commit reachability check confirms the SHA remains the advertised `main` tip.

The five textual holes establish that the checked-in tree contains admitted proof terms at those locations, if the prior source scan is accurate. They do **not**, without tracing imports/declarations, show which exported exact-minimum theorems depend on the holes. Conversely, the README's “Lean verifies” design does not establish all generated results are complete. No dependency map, `#print axioms`, or build is asserted here.

The browser could retrieve the project README but not raw files or `paper/main.pdf` via direct URL in this pass (404/fetch errors). Therefore detailed paper metadata and theorem inventory remain explicitly unavailable; don't turn the README's pointer into a bibliographic citation. A direct repository checkout/inspection of the PDF and pinned source can resolve this.

## Classification kept separate

- **Mathematical correctness:** Wesonga's theorem is a paper-reported, source-formalized fixed-depth AC⁰ PARITY lower bound; not independently kernel-checked during this audit. Empirical exact-minimum claims are source-level contracts with five reported admitted holes and an uncompleted hole-dependency analysis; no blanket correctness assertion.
- **Formal/publication status:** Wesonga: arXiv v1, no venue verified; stated Lean 4.33.1 / Mathlib 4.33.1. Empirical: public GitHub project, Lean 4.28.0; associated PDF metadata/publication not verified. Neither project was built here.
- **Novelty relative to this repository:** Wesonga formalizes a theorem in a distinct unbounded-fan-in constant-depth model, so it does not establish or subsume local fan-in-two gate-count, low-excess, or SAT-encoding theorems. Empirical is closer to local free-NOT AND-DAG minima, but constants, output conventions, gate order and hole dependencies need normalization/audit before result-level comparison. This is not an originality determination for local results.

## Actionable provenance follow-up

1. Retrieve `paper/main.pdf` at the pinned Empirical SHA and capture its title page, date/version, authors, and any venue/DOI; if no publication metadata is present, retain “unverified manuscript.”
2. At each pinned commit, inspect all imports and exported `Statements*.lean` declarations to build a transitive map from the five `sorry` terms to theorem statements. This is a source/dependency audit, distinct from a build.
3. If later authorized, build each exact snapshot and save `#print axioms` output for the named target declarations; do not infer axiom closure from source grep.
4. Preserve the model caveats before using the Empirical project to validate local `GateElim`: prove a semantics/size correspondence including constants, signed output, unused wires and missing/dead references.

## Sources

- Wesonga arXiv record and version history: https://arxiv.org/abs/2609.24188
- Wesonga DOI: https://doi.org/10.48550/arXiv.2609.24188
- Wesonga source SHA: https://github.com/formalcs/circuit-complexity/tree/8b1a1afd4a816edb0ed0716f20ec739ab2c033d9
- Empirical Circuit Complexity repository: https://github.com/SamuelSchlesinger/empirical-circuit-complexity
- Empirical source SHA: https://github.com/SamuelSchlesinger/empirical-circuit-complexity/tree/a8c63aa4fa893555bb34d949ebc9ca6f25738903
- Local source note: [`knowledge/papers/lean-formalization.md`](../papers/lean-formalization.md)

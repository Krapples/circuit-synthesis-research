# Luna follow-up: explicit lower bounds and gate-elimination ceilings

**Date:** 2026-12-01. **Scope:** Critical, bounded primary-source pass on what established general-circuit lower bounds and gate-elimination limits say about recursive elimination, the local `fix_many` theorem, and low-excess synthesis. This supplements [the gate-elimination lineage](../papers/gate-elimination-lineage.md); it does not reprove local Lean results or make a novelty claim.

## Main conclusion

The closest general limitation is Golovnev–Hirsch–Knop–Kulikov (GHKK), *On the Limits of Gate Elimination* (MFCS 2016). It is a limitation on a formalized induction method, not a universal upper bound on circuit lower bounds. For fixed-size batches of arbitrary variable substitutions, stable-gadget composition constructs functions for which every permitted batch causes only bounded loss in the specified measure. For gate-plus-input measures, their Theorem 5/Corollary 7 make the per-step loss independent of the coefficient on input count. The constructions depend on the selected batch size and chosen substitution-invariant function family.

This gives a useful adversarial check for a proposed generic recursive-elimination lemma: test whether its target class is closed under composing arbitrary base functions with an `m`-stable gadget. If it is, and if the lemma's step hypotheses apply uniformly to the composed family, GHKK's composition argument can obstruct a uniform saving claim. The repository's SAT-language target is not known to have this closure, and its witness/certificate conditions are target-specific, so GHKK does not refute the local `fix_many` theorem or its SAT application.

## Full-text theorem reviewed

Alexander Golovnev, Edward A. Hirsch, Alexander Knop, and Alexander S. Kulikov, “On the Limits of Gate Elimination,” *41st International Symposium on Mathematical Foundations of Computer Science (MFCS 2016)*, LIPIcs 58, Article 46, pp. 46:1–46:13, published 2016-08-19, DOI [10.4230/LIPIcs.MFCS.2016.46](https://doi.org/10.4230/LIPIcs.MFCS.2016.46), [open proceedings record and PDF](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2016.46). I reviewed the full 13-page proceedings PDF, including definitions and proofs in §§3.1–3.4, the application limits in §4 and open directions in §5. It is peer-reviewed MFCS proceedings, not merely an arXiv lead.

The paper's circuit model is a binary Boolean DAG with unrestricted fan-out; size counts binary gates, while `inputs(C)` counts input nodes (PDF pp. 1–2). A substitution of a set `R` of `m` variables simultaneously replaces each `r∈R` by a Boolean function of the variables outside `R`; its batch size is `m` (Definition in §3.1, PDF p. 5). For any complexity measure `μ` that is subadditive under circuit composition, Theorem 3 states: if `g` is weakly `m`-stable and `h=f∘g` is obtained by replacing each input of `f` with a disjoint copy of `g`, then every `m`-substitution `ρ` satisfies

`μ(h) − μ(h|ρ) ≤ m·μ(g)`.

Weak `m`-stability means: for every set `Y` of at most `m` gadget variables, assignments to the other gadget variables can force the gadget to 0 and to 1 independently of `Y` (Definition 2). The proof repairs each affected gadget using at most one new copy, so at most `m` copies restore the original composed function (PDF pp. 6–7). For gate count, `MAJ_(2m+1)` is a concrete weakly `m`-stable gadget; Lemma 1 gives the explicit loss bound `gates(h)−gates(h|ρ)≤4.5(2m+1)m` and a corresponding additive upper bound on `gates(h)` (PDF p. 6).

For `μ_α(C)=gates(C)+α·inputs(C)`, an `m`-stable gadget `g` gives Theorem 5:

`μ_α(h) − μ_α(h|ρ) ≤ m·(gates(g)+α)`.

Here `m`-stable is stronger: after assigning variables outside any set `Y` of at most `m+1` variables, the gadget can be made equal to any selected `y∈Y` or its negation. Lemma 6 proves random gadgets are `m`-stable with high probability for `k=Ω(2^m)` inputs, and Corollary 7 applies the loss bound to `h=f∘g` for arbitrary `f`. The precise conclusion is a barrier to using these `m`-substitution induction measures for superlinear bounds on that composed class; the authors explicitly state that the numerical linear coefficient depends on `m` (PDF pp. 7–8). The computer-assisted 1-stable, five-input, 11-gate gadget yields an 11n ceiling for one-substitution gate-count arguments in that construction (p. 8).

The source also separates restrictions from stronger substitutions: ordinary bit fixing alone only yields 2n-type bounds for the cited general class; Stockmeyer uses two consecutive substitutions and a symmetric-function invariant; affine-disperser proofs track `gates+inputs`; FGHK/Li–Yang use local trouble potentials and quadratic substitutions. Thus GHKK cannot be read as ruling out a better potential, target-specific function analysis, a larger substitution batch, or a structural invariant outside its subadditive composition framework (PDF pp. 2–5, 10–11).

## Comparison with repository results

| Repository item | External comparison | Resulting classification |
|---|---|---|
| Counted-AND/OR/NOT `gate_elim_two` and `fix_many` | GHKK studies unrestricted binary Boolean DAGs but its theorem is about a uniform gate-elimination proof over a function family stable under substitutions. The local SAT proof additionally uses SAT-string structure, witnesses, and quantified survivor essentiality. No reduction shows the SAT target family is closed under stable-gadget composition. | Local theorem not subsumed or contradicted. Exact local theorem hypotheses and SAT application remain project-level evidence. |
| Free-NOT AIG `restrict_eliminates` | GHKK counts arbitrary binary Boolean gates. A complemented-edge AND DAG charges AND nodes and makes NOT free. A translation must preserve size accounting in both directions; general `B₂` gate counts cannot be silently substituted for free-NOT AND counts. | Related elimination pattern, distinct model. |
| Low-excess graph/certificate methods | GHKK's parameter is substitutions per induction step and a compositional measure, not `e=B−m+1`, treewidth, port count, or distinction deficit. Its result gives no low-excess FPT algorithm and no lower bound for DAGs with excess `e`. | Orthogonal parameters; no transfer. |
| Recursive `fix_many` saving | GHKK supplies a stress test for generic claims but does not imply every `m`-variable restriction only saves `O(m)` gates: the loss bound applies to its explicitly constructed `h=f∘g`, under the source's substitution definition and measure. | Conditional method limitation, not a target-independent gate-removal theorem. |

The paper's opening recap also illustrates why basis/model accounting matters: Schnorr parity is `3(n−1)` for `U₂`/De Morgan gates with free NOT but only `n−1` in full `B₂`, where XOR is allowed (PDF pp. 2–3). Elimination results must carry the basis, NOT cost, input term, and function promise. A constant-factor basis simulation can transfer asymptotic statements only after specifying the simulation and what is counted; exact finite bounds do not transfer automatically.

## Actionable checks for Sol

1. When assessing a *generic* `fix_many` extension, state the target class `F`, allowed substitutions, potential `μ`, stopping predicate and class-invariance proof. Then test closure of `F` under `f∘g` for an `m`-stable gadget. If the closure and step assumptions hold, explicitly derive the GHKK contradiction to any claimed per-batch saving stronger than the repair cost.
2. For target-specific SAT-string elimination, use the contrary possibility productively: identify which parse, marker, or witness predicate fails under `f∘g`. That failure is the exact reason the general barrier does not apply and may be the structural source of extra saving.
3. Do not infer additive multi-step saving from isolated one-step gate deletion. Record the residual function and potential after every restriction, prove the next restriction is legal for that residual, and charge gates that become dead only once. For shared DAGs, count all consumers and successor cones after each simultaneous substitution.
4. Keep low-excess synthesis claims separate from gate-elimination barriers until a lemma connects the cycle-rank parameter to restriction loss or to an equivalent parameter-preserving decomposition.

## Review status and limitations

- **Mathematical correctness:** GHKK theorem definitions/proofs were read in the published full text; I did not independently reconstruct every gadget lemma or verify their computer-assisted search.
- **Publication:** peer-reviewed MFCS 2016, LIPIcs 58, pp. 46:1–46:13; DOI verified on the publisher record (publication date 2016-08-19).
- **Novelty:** no novelty conclusion for repository `fix_many`, low-excess FPT, or certificate-rank claims. This pass found no external theorem with those local identifiers or exact target statement; identifier search is not an equivalent-formulation completeness proof.
- **Search boundary:** exact-term and citation-chain searches concentrated on GHKK, gate elimination, recursive substitutions, local gate savings, and basis transfer. No broad survey of all old circuit-complexity textbooks was repeated; foundational Schnorr/Stockmeyer/Blum and newer affine-disperser results are already treated in the linked lineage note.

# Luna follow-up: SAT encoding propagation and synthesis pruning

**Date:** 2026-12-01. **Scope:** bounded audit of mathematically sound propagation and pruning that may help exact Boolean circuit topology synthesis. This note adds one adjacent, full-text-reviewed propagation framework and consolidates the precise transfer boundary against existing repository reviews. It is not a certification of local SynSat clauses or a broad claim that all relevant literature has been exhausted.

## Repository baseline reviewed

The existing knowledge base already covers the closest circuit-specific sources, so this follow-up does not duplicate their details:

- [`papers/sat-encoding-pruning.md`](../papers/sat-encoding-pruning.md) reviews direct bounded-DAG truth-table encodings, CEGAR, SAT proof meaning and proof/encoding boundaries.
- [`synthesis-pruning-propagation-prior-art.md`](synthesis-pruning-propagation-prior-art.md) reviews Kojevnikov–Kulikov–Yaroslavtsev (KKY), Haaswijk et al., Riener–Ehlers–Fey CEGAR, and eSLIM; it maps these to SynSat and classifies first-gate, output, symmetry and no-reapplication rules.
- [`synthesis-encoding-symmetry-topology-audit.md`](synthesis-encoding-symmetry-topology-audit.md) reviews fence families, topology coverage, symmetry actions and auxiliary-variable projection.
- [`synthesis-propagation-second-pass.md`](synthesis-propagation-second-pass.md) reviews propagation-complete cardinality encodings and why local AMO/EO propagation guarantees do not imply whole-synthesis pruning.
- [`sat-pruning-second-pass.md`](sat-pruning-second-pass.md) reviews proof-producing symmetry and global symmetry barriers.

The reviewed local implementation points are [`synthesis.cpp`](../../synsat/synthesis/synthesis.cpp) (structural selectors around lines 834–922; symmetry around 1459–1557; no-reapplication around 1559–1616; per-row semantics around 1758–1860; certified-floor creation at line 2609 and proof-mode floor selection at lines 2641–2642) and `sat-search/cube_search.py` (restriction/elimination and optional filters). The inherited local review identifies these mechanisms as proof obligations, not all independently verified rules. Current dirty implementation files were not audited for this note.

## Additional primary source: Boolean equi-propagation

Amit Metodi, Michael Codish, and Peter J. Stuckey, “Boolean Equi-propagation for Concise and Efficient SAT Encodings of Combinatorial Problems,” *Journal of Artificial Intelligence Research* 46 (2013), 303–341. DOI: [10.1613/jair.3809](https://doi.org/10.1613/jair.3809); open full text: [JAIR PDF](https://jair.org/index.php/jair/article/download/10804/25790) and [arXiv:1402.0568](https://arxiv.org/abs/1402.0568). The arXiv record says submitted 2014-02-04 and gives the JAIR journal reference. The PDF front matter states submitted 09/12 and published 03/13. The arXiv entry records text overlap with arXiv:1206.3883, an earlier version; this summary relies on the final JAIR article’s mathematical text.

### Exact reviewed statements and technique

The source models a constraint fragment as a Boolean formula `φ` and an existing set `E` of literal/constant equalities. A monotone equi-propagator `μφ` returns `E'` with `E ⊆ E'` and every equality in `E'` entailed by `φ ∧ E`; a *complete* equi-propagator returns all such equality consequences (JAIR §3.1, pp. 308–309; PDF lines 267–291). Thus this is logically sound strengthening, not heuristic assignment.

- **Theorem 3 (JAIR p. 309):** complete equi-propagation derives every literal made true by unit propagation on any clausal representation of `φ` together with the equality assumptions `E` (PDF lines 303–313). The proof uses entailment soundness of unit propagation and completeness of the equality consequences.
- **Theorem 8 (JAIR p. 311):** repeated application of monotone equi-propagators to the fragments of a constraint model is confluent: the final equality fixpoint is independent of application order (PDF lines 428–442).
- **Proposition 2 (JAIR pp. 311–312):** complete propagation can be implemented by unifying equalities in `E` into `φ` and testing which equalities are entailed by the unified formula (PDF lines 443–475). The authors describe SAT checks of `unify_E(φ) ∧ ¬(l₁↔l₂)` for candidate pairs; this can be as hard as SAT itself, motivating small fragments (PDF lines 599–617).
- **Theorem 9 (JAIR p. 312):** when a clause set `C` entails equalities `E`, unit propagation on the unified clause set `unify_E(C)` is at least as strong as unit propagation on `C` (PDF lines 476–516). Substitution of proved equalities can therefore simplify and strengthen the remaining encoding.

The paper explicitly says complete equi-propagation is NP-hard in general but may be practical on small portions; it combines exact fragment-level reasoning with cheaper ad hoc propagators and partial evaluation. It presents BEE for finite-domain constraint models, and reports encoding-size/runtime experiments on those benchmarks. The experimental claims are not circuit-synthesis results and no runtime improvement for SynSat is inferred here.

### Exact-synthesis relevance and non-transfer boundaries

This is a potentially reusable **local propagation-generation pattern** for exact synthesis. For a small fragment containing gate-type/operand selectors, phase variables and per-row gate semantics, one could derive literal equalities or fixed values implied by the fragment plus current equalities, substitute them into connected fragments, and iterate to a fixpoint. Theorem 3 and Theorem 9 provide mathematical guidance about entailment and propagation strength. One can first use cheap ad hoc truth-table rules, invoking SAT equivalence checks only on small fragments if measured cost warrants it.

The safe conclusion is limited:

1. Any emitted equality must be entailed under the exact local gate relation and current assumptions. It may then be substituted without losing any satisfying assignment of that constrained relation (modulo the standard projection/reconstruction bookkeeping for eliminated variables).
2. Fragment boundaries matter: an equality valid in one isolated relation may fail after a different intended relation, gate basis, phase convention, output condition or partial-function care set is substituted. The fragment must include all assumptions on which the equality depends.
3. This can strengthen propagation and shrink CNF; it does not, by itself, rule out a gate count or topology. A branch may be removed only when the local relation plus assumptions is inconsistent, or when a separate admissible mathematical bound excludes every completion at the target budget.
4. It does not establish that SynSat’s existing filters are sound, that stronger propagation speeds up its instances, or that an existential auxiliary-variable encoding retains the required circuit projections. Those require exact encoding and reconstruction arguments.

### Classification

| Dimension | Status |
|---|---|
| Mathematical correctness | Established source theorem: fragment-local entailed equalities; Theorems 3, 8, 9 reviewed in final journal text. No independent formalization performed. |
| Publication/review | Published JAIR 46 (2013), pp. 303–341. JAIR full text reviewed; arXiv metadata/version history checked. |
| Novelty relative to repository | Established adjacent propagation method; no claim of novelty or direct subsumption of local synthesis pruning. |
| Local applicability | Candidate preprocessing/propagation technique only; not implemented, benchmarked or proved against SynSat’s exact model. |

## Synthesis-level conclusions retained

- A correctness-preserving normal form or orbit representative argument is needed before removing circuit models. KKY’s optional fanout/dependency restrictions and Haaswijk’s chain-specific rewrites remain model-scoped; they are not generic AIG/DAG rules.
- A fence is useful as a complete partition only when the union of searched fence families covers all target DAGs. A selected fence alone gives a restricted-topology result.
- Symmetry clauses require an actual action preserving the full specification, basis, size, topology constraints and at least one extension of each projected circuit orbit when auxiliary variables are present.
- CEGAR over truth-table rows is sound when each relaxed CNF includes every full-valid candidate; SAT candidates need full care-set checking. Don't-care propagation from a fixed outer context applies to local replacement (eSLIM), not unconstrained total-function synthesis.
- AMO/EO propagation strength is a property of a selector constraint and its input literals. It does not prove a semantic topology choice can be excluded.
- Solvers can make their own sound deductions; heuristic branching and empirical scores only order search. Any external exclusion clause used to establish UNSAT needs an entailment proof or a proved admissible bound in the exact circuit model.

## Actionable next checks

1. Choose one small existing selector/row fragment and write its exact relation and projection variables before trying equi-propagation. Search for equalities among operands, gate values or selectors under those assumptions; keep a proof obligation per equality.
2. Compare ad hoc truth-table propagation against SAT-checked fragment equivalence only on that bounded fragment; record preprocessing cost and resulting CNF/solver changes separately.
3. If a propagated fragment becomes inconsistent, produce a checkable local derivation or proof trace and verify that the assumptions are entailed by the parent synthesis instance. Do not promote mere propagation strength to a circuit lower bound.
4. Continue the clause-by-clause audit for each opt-in SynSat pruning flag, including the exact basis and NOT-counting convention, before enabling it in proof-producing search.

**Review limits:** This was a targeted pass. KKY, Haaswijk, eSLIM, CEGAR, cardinality encodings and symmetry theory are cross-referenced from the existing full-text reviews rather than rereviewed here. No local code, proof, benchmark, test or build was run. No citation absence is used as evidence of originality.

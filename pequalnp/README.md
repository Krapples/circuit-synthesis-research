# PEqualNP research entry point

This directory is the repository-level entry point for PEqualNP-specific work. The active
lease-bound unit remains in [`sat-search/results/pequalnp/L-meta-124788/`](../sat-search/results/pequalnp/L-meta-124788/)
until that unit is finished and the desk lease is released. Its CNFs, proof files, run scripts,
logs, and working Lean source stay beside the unit record so the active workflow can resume without
path changes.

Earlier unit records remain under [`sat-search/results/pequalnp/`](../sat-search/results/pequalnp/).
This index avoids copying them or changing their provenance. Once a unit is no longer active, a
future migration can move its complete record under `pequalnp/results/` after updating all links
and validating its certificates and replay commands.

## Entry points

- [Authoritative workflow](../AGENTS.md) defines desk leases, proof checks, and submission rules.
- [PEqualNP proof notes](../sat-search/NOTES_PEQUALNP_PROOFS.md) summarize upstream and local model
  boundaries and porting cautions.
- The local Lean project is [under `research/lean`](../research/lean/), including the pinned
  external PEqualNP dependency, `SatBridge` transfer proofs, and the separate
  [`PEqualNPResearch` library](../research/lean/PEqualNPResearch/EdgeCycleLeafUpper.lean).
- The maintained `edgeCycleLeaf_upper` theorem verifies an 8-gate upper-bound witness for its
  exact 8-input edge-cycle-with-leaf function in the pinned PEqualNP model. It is an upper bound,
  not a minimum claim; the archived scratch proof source and compile history are under
  [`archive/pequalnp/L-meta-524/`](../archive/pequalnp/L-meta-524/).
- The two repository-specific graph and fanout checkers are
  [`pequalnp_graph_check.py`](../sat-search/experiments/pequalnp_graph_check.py) and
  [`pequalnp_fanout_check.py`](../sat-search/experiments/pequalnp_fanout_check.py).
- Search internal and external claim records through the
  [mathematics registry](../knowledge/README.md).

`sat-search/experiments/` remains a mixed legacy collection of benchmark drivers and research
checkers. These PEqualNP scripts stay there until their import and record references can be
migrated as a separate validated step.

## Solver integration

SynSat provides the general DIMACS CDCL interface and Python binding documented in its
[normative reference](../synsat/README.md). PEqualNP-specific scripts may use that interface when
the exact CNF, circuit semantics, witness decoder, and proof checker are part of the run contract.
Choose and record the backend per target and encoding; the repository preference for SynSat where
applicable does not claim universal performance superiority or upgrade a solver verdict into a
verified lower bound. Use each unit's README and manifest for its active solver settings, checked
artifacts, and open obligation.

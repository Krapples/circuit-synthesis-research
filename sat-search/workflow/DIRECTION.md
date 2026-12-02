# Research direction record

This file tracks candidate mathematical directions and closed branches. The authoritative task
ordering and solver strategy are in [`AGENTS.md`](../../AGENTS.md) and the prioritized research
backlog in [`RESEARCH_NOTES.md`](../../RESEARCH_NOTES.md); this page is not a competing priority
policy.

## Candidate research directions

Complete-function FPT synthesis, counted-NOT and nonmonotone synthesis, affine certificate
reconstruction, construction upper bounds, and hybrids with SAT remain candidate areas. Audit proofs
separately from the prototypes that motivated them. Confirm a candidate with small independent
enumeration or a formal proof before making an asymptotic claim. SynSat is the primary general-CNF
research backend wherever applicable; backend comparisons remain scoped to their exact workload.

## Closed directions and what would reopen them

- The guarded family closes the universal `rank(H) <= 2e` direction.
- Sharing-only FPT for arbitrary partial labels: reopen only with a new restriction that addresses
  the known hardness.
- Explicit enumeration superseded by certificate completion: archived.
- Provider matching, exact rectangle allocation, capacity refinements: reopen on evidence of
  stronger whole-function bounds or an end-to-end benefit.
- SAT propagation changes: reopen with a measurable effect or a new sound pruning argument.

When closing a direction, record why and what result would justify reopening it.

## Candidate targets

The following broad targets are retained as a non-ranked list; task ordering and effort split follow
[`AGENTS.md`](../../AGENTS.md) and [`RESEARCH_NOTES.md`](../../RESEARCH_NOTES.md):

- stronger general lower bounds;
- exact synthesis algorithms that shrink the search space;
- nonmonotone AND/OR/NOT circuits;
- practical complete-function FPT synthesis;
- shared-subexpression construction;
- adaptive analytical branch-and-bound;
- hybrids with SAT that show measurable gains.

The [verification audit](../verify/AUDIT.md) supplies the reference, the differential harnesses and
the evidence manifests. Rule combinations without coverage stay disabled. Historical verification gaps are
recorded there and do not block new work.

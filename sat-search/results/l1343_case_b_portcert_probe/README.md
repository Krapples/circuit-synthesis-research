# L-meta-1343 case-B certificate-port probe

## Question

Can the complete-monotone certificate port bounds strengthen the forced-prefix
lower bound on the sole open case-B branch? The exact scope is the 11-input
monotone graph target, prefix `OR(6,9), OR(7,10), OR(1,4), OR(6,7)`, and total
gate budget 18 (14 gates remain after the prefix).

This probe was motivated by the prior port-certificate corpus results, which
showed stronger whole-target lower bounds on some complete monotone functions.
The repository notes do not establish coverage for this exact fixed-prefix
combination, so each result here is a computational bound comparison rather
than an audited theorem about prefix-aware use.

## Method

The reproducible driver constructs the target's complete monotone term family
and evaluates `multi_gate_lb(masks, pinned_prefix, depth=2, port=costs)` under
the existing port API. It compares the baseline monotone port costs with
certificate compatibility, rank, clique, and exact costs. For rank, clique,
and exact costs, it also enables the output-region certificate refinement.
Each certificate profile is evaluated with the ordered port partition enabled
and disabled. The full `ordered_prefix_bound` for the same prefix is recorded
separately.

The driver builds each distinct port-cost table once and reuses it for both
ordered modes. That reduced cost-table construction from 15 builds (47.416 s)
to eight builds (28.575 s), a measured 39.7% reduction for this batch, while
retaining all 15 bound evaluations.

The run covers 15 profiles: every forced-prefix port bound is **17**, whether
or not the certificate refinement and ordered partition are enabled. The
independent ordered-prefix bound is **18**, equal to the circuit budget. Thus,
the certificate-port route does not strengthen the existing bound and does not
exclude this branch.

| Measurement | Result |
| --- | ---: |
| Certificate/port bound evaluations | 15 |
| Distinct port-cost tables built | 8 |
| Forced-prefix port bounds | 17 for all profiles |
| Existing ordered-prefix bound | 18 |
| Median port-cost table construction | 3.544 s/table |
| Total port-cost construction | 28.575 s |
| Total forced-prefix bound evaluation | 0.345 s |
| Lean proof or axiom audit | Not run; this is a computational probe |

No SAT run was repeated: a bound of 17 does not prune an 18-gate candidate,
and the existing solver-facing prefix precheck therefore gains no exclusion
from these options.

## Interpretation

The two bounds see different information. `ordered_prefix_bound` builds the
fixed prefix's boundary rows and checks projected suffix-input requirements.
`multi_gate_lb` starts from the whole target and uses consequences of the
pinned direct-input gates, including their forced-repeat set. The current code
combines them only as a maximum; it has no state that joins prefix-boundary
projections with certificate-port requirements. The valid combined lower bound
is therefore still 18, and adding 18 and 17 would not be justified.

No prefix-conditioned certificate-cost helper was found. Such a helper would
need an argument that the complete-monotone certificate port constraints
remain valid when restricted to the exact projected suffix states. Until that
is proved and checked, this route stays exploratory.

A preliminary local revision pinned opcode 0 for the fourth gate and therefore
tested an AND gate. That result was discarded. The final driver pins opcode 1,
the repository's encoding of `OR(6,7)`, and its recorded ordered-prefix bound
is 18 as expected.

## Artifacts

- `run.json`: per-profile bounds, phase timings, scope, and source hashes.
- `../../experiments/l1343_case_b_portcert_probe.py`: reproduction driver.
- Prior SAT status and exact branch history: [deeper-prefix report](../l1343_case_b_deeper_prefix/README.md).

Reproduce from the repository root:

```powershell
python -B sat-search/experiments/l1343_case_b_portcert_probe.py --output sat-search/results/l1343_case_b_portcert_probe/run.json
```

## Current obligation

The sole branch remains open. The next mathematical task is to compare the
constraints retained by the exact ordered-prefix bound with those seen by the
forced-repeat port bound, then look for a sound prefix-conditioned combination
that captures information the two bounds currently do not combine. Until such
a bound exceeds 18 or a complete SAT/UNSAT result is obtained, the branch stays
open.

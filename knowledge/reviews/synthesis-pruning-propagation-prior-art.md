# Prior art review: sound pruning and propagation in exact synthesis

*Review date: 2026-12-01. Scope: sound candidate/topology elimination and truth-table propagation in exact Boolean circuit synthesis (SAT topics 23–25). This review compares primary literature with the existing synthesis notes and implementations; it does not certify every local optional pruning clause.*

## Findings

The closest established synthesis literature is Kojevnikov–Kulikov–Yaroslavtsev (2009) for general DAG encodings and Haaswijk–Soeken–Mishchenko–De Micheli (2019/2020) for Boolean-chain encodings and completeness-preserving normalization. Their results support a useful distinction:

1. **Semantic normalization** removes only representations for which a same-cost representative is proved to exist (for example, unused gates and trivial identity/projection gates in the stated Boolean-chain model).
2. **SAT propagation/encoding choices** such as one-hot, sequential, or native exactly-one constraints change formula size and propagation behavior, but not the represented circuit set when correctly encoded.
3. **Target-derived admissible bounds** can exclude a gate choice only if the bound is proved for every circuit in the exact target model.
4. **Topology families, fanout restrictions, windowing, and local replacement** are not globally complete lower-bound methods unless coverage or a semantics-preserving extension theorem is supplied.

The literature does not justify transferring every Boolean-chain normalization to SynSat's AIG/free-complement or counted-NOT models. In particular, the arbitrary-B2 reapplication rewrite relies on the ability to replace the second two-input operator by an arbitrary two-input Boolean function. A restricted AND/inverter basis needs its own rewrite and cost proof. The implementation itself marks several proof-compatibility boundaries, so the safe status is “local proof obligation / not certified here,” not “literature established.”

## Primary-source results

### Exact circuit encodings and complete-model normalization

Kojevnikov, Kulikov, and Yaroslavtsev encode a bounded-size circuit as a DAG with input nodes, two-input gates labeled from a basis, and one or more outputs. Their construction selects predecessor wires and gate operators, then propagates each node's value on each truth-table row. The paper's encoding section (pp. 3–5, especially the node-value and operator clauses) gives the direct precedent for truth-table simulation as a SAT encoding. Their complete truth-table method can represent arbitrary sharing/fan-out in the stated DAG model. They also discuss optional restrictions such as fan-out at most two or chain dependency; these restrict the circuit class and are explicitly unsuitable for proving unrestricted lower bounds unless a separate normalization theorem establishes completeness. Thus, the safe general lesson is that a CNF UNSAT result is only as broad as its modeled topologies.

Haaswijk et al. study exact synthesis of Boolean chains with two-input Boolean operators. In §III and the symmetry-breaking section (journal pp. 873–876; paper text §§III–IV), they give three encoding families (SSV, MSV, DITT) that differ in which selectors and per-row values are explicit. They trade variable and clause counts; the paper's experiments show no general monotonic relation between encoding strength/constraint count and runtime. Their six optional symmetry breaks include: excluding trivial operators; requiring every step to be used; no reapplication; colex ordering of operands; operator ordering for equal operands; and ordering symmetric primary inputs. The authors justify these as preserving a representative of every minimum Boolean chain in their model. This is an exact-chain result, not a blanket theorem for arbitrary AIG DAGs or counted inverter costs.

The no-reapplication rule is especially model-dependent. In the paper's arbitrary two-input operator basis, if a later operator uses the output of an earlier gate together with one of that gate's inputs, composition is a Boolean function of the earlier gate's two inputs and can be implemented directly by one allowed two-input operator. For a restricted basis, this replacement operator may be unavailable, or may cost more than one gate. Consequently, this argument transfers only after checking each gate, phase, output convention, and cost in the local basis.

### Counterexample-guided refinement

Riener, Ehlers, and Fey's CEGAR-based existential/universal synthesis encodes bounded-DNF candidates against an initially finite set of examples, checks a candidate against the full specification, and adds a counterexample when needed (§§2–3, 5). Their loop distinguishes a candidate that is consistent with the current sample from one valid for the full specification. Incremental queries reuse the learned constraints when adding rows. This is a sound refinement pattern, but their candidate class is bounded DNF rather than arbitrary circuit DAGs.

For a finite truth-table circuit encoding, the soundness argument is simple: the CNF constrained on a subset of specified rows is a relaxation of the full-row CNF. If that relaxation is UNSAT, the full problem is UNSAT. A SAT model must be evaluated on all specified rows; any violating row is added, and only a fully checked candidate is a witness. The procedure makes finite progress if each counterexample is a new cared row. On a partial function, unspecified rows must remain unconstrained; forcing arbitrary values on them can remove valid implementations.

### Local circuit improvement and don't-care propagation

Reichl, Slivovsky, and Szeider's eSLIM models local circuit replacement using a Boolean relation describing which local input/output patterns preserve the enclosing circuit's behavior (SAT 2024, §§3–5). They compute forbidden patterns through SAT checks of disagreement between the original circuit and a replacement context; the allowed relation is the complement of the forbidden patterns. Any replacement implementing that relation preserves the complete enclosing circuit function. This is a principled way to propagate controllability and observability don't-cares for a *local replacement*.

The guarantee is not that every globally smaller circuit is found. Window-based search limits the replacement context and can miss improvements outside the chosen window. Also, a standalone total-function minimum problem has no outer context supplying observability don't-cares: its truth-table rows remain required. eSLIM therefore provides a safe local-rewrite method when a surrounding circuit is fixed, not a shortcut for unconstrained global synthesis.

## Local SynSat correspondence

Line references below are to the checked-out repository at review time.

| Local mechanism | Location | Literature relation and exact limit |
|---|---|---|
| CEGAR row loop | [`synthesis.cpp`](../../sat-search/native/experimental_cdcl/synthesis.cpp#L466), roughly lines 466–545 | Matches the relaxed-row/refine/check pattern. The candidate is checked against cared rows and violating fresh rows are added. A relaxed-row UNSAT excludes all full-care-set circuits only when the encoded topology/model itself covers the intended circuit class. |
| Per-row values and gate/operator choices | [`synthesis.cpp`](../../sat-search/native/experimental_cdcl/synthesis.cpp#L736), lines 736–801, 831–917, 1617 onward | Same general idea as KKY and the Haaswijk encodings. Exactly-one implementation policy (native, pairwise, sequential/prefix) is a CNF encoding choice; it must preserve the selector semantics. |
| First-gate bound and target pruning | [`synthesis.cpp`](../../sat-search/native/experimental_cdcl/synthesis.cpp#L804), lines 804–829; also `cube_search.py` lines 1597–1624 and 2062–2073 | A target-derived floor can exclude a first-gate choice when proved for the exact live-gate/free-complement model. Do not interpret an empirical score or cached witness as a lower bound. |
| Output canalization pruning | [`synthesis.cpp`](../../sat-search/native/experimental_cdcl/synthesis.cpp#L861), lines 861–872 | Target property can safely rule out a final-gate input choice only if the claimed implication is valid for the target semantics and gate model. It is an opt-in local rule, not a general literature normalization. |
| Gate ordering and signed symmetry | [`synthesis.cpp`](../../sat-search/native/experimental_cdcl/synthesis.cpp#L1439), lines 1439–1552 | A true specification-preserving input symmetry can support orbit reduction. Auxiliary/topology constraints and other active pruning options still need compatibility. The C++ comments explicitly define a restricted proved-compatible option scope at lines 30–48 and 1456–1464. |
| Basic/full no-reapplication | [`synthesis.cpp`](../../sat-search/native/experimental_cdcl/synthesis.cpp#L1554), lines 1554–1611 | Closest to Haaswijk's chain rule, but the external proof is for arbitrary two-input Boolean operators. SynSat's AND/inverter encoding and phase accounting require local proof. The code requires full no-reapplication only in increasing minimum-AIG search (around lines 2410–2412). |
| Proof-producing lower-bound path | [`synthesis.cpp`](../../sat-search/native/experimental_cdcl/synthesis.cpp#L2434), lines 2434–2500 | The implementation chooses `certified_math_lower_bound` when producing a proof (around lines 2494–2498); heuristic/lookup floors cannot silently replace the proof. This is the right boundary between sound pruning and search guidance. |
| At-most-k/padded direct encoding | [`cube_search.py`](../../sat-search/cube_search.py#L39), lines 39–85, 79 onward | `require_used=False` omits reader clauses, allowing padded at-most-k models; output extraction and gate accounting must respect that convention. |
| Experimental CDCL settings | [`synsat_adapter.py`](../../sat-search/native/experimental_cdcl/synsat_adapter.py) | Clause subsumption, binary implication simplification, branching, and clause minimization are solver operations, not mathematical circuit-space exclusions. A solver heuristic may change runtime without changing completeness only under the solver's documented semantics. |

### Local conclusion by classification

- **Established by primary literature within stated model:** per-row truth-table circuit encodings for bounded DAGs; Boolean-chain normalizations and symmetry reductions under the arbitrary B2 operator model; CEGAR refinement for bounded candidate families; context-aware local replacement through exact don't-care relations.
- **Applicable as a proof pattern, requiring a local semantic bridge:** row CEGAR for SynSat; symmetry reduction for a target-invariant group; first-gate or final-gate pruning backed by a proved admissible bound; exact-one encoding substitutions.
- **Not justified by these sources alone:** arbitrary B2 no-reapplication in an AIG/free-NOT model; fanout restrictions as a lower-bound encoding for unrestricted DAG circuits; incomplete topology-family UNSAT as a global lower bound; eSLIM local don't-cares as unconstrained global-function don't-cares; any runtime heuristic as a sound clause exclusion.

## Recommended audit and research actions

1. For every opt-in pruning flag, record a small proof obligation: target semantics, exact gate basis/phase convention, cost, circuit class, and a reconstruction or same-cost representative argument. Mark rules lacking that artifact as heuristic-only or leave them outside proof-producing mode.
2. For each topology restriction, state whether the run is a constructive search, a restricted-model result, or a complete lower-bound proof. A lower-bound claim needs a coverage theorem from arbitrary target circuits to enumerated topologies.
3. Preserve the CEGAR invariant: all full-valid candidates satisfy every current row; every counterexample is a new cared row; SAT candidates are checked on the entire care set. If a run yields UNSAT, retain the exact row CNF trace and show its relation to the intended full encoding.
4. Use eSLIM-style Boolean relations for *contextual* replacement and propagate don't-cares through a verified surrounding circuit. Keep global target rows fixed unless a valid global specification relation says otherwise.
5. Treat encoding alternatives as propagation engineering. Benchmark them, but do not call one mathematically stronger unless the projected satisfying-circuit relation is characterized and the implication is proved.

## Review status and open points

Primary full-text review completed for the SAT 2009 circuit-encoding paper, Haaswijk et al. journal paper, Riener et al. CEGAR paper, and eSLIM SAT 2024 paper. The summaries above identify section/page locations; no theorem number is asserted where the paper presents a construction or algorithm rather than a numbered theorem. Local source locations were inspected for the cited mechanisms, but no local implementation was edited, built, or exhaustively audited. Open: a clause-by-clause soundness proof for every SynSat opt-in pruning option; an independently checked proof that local no-reapplication preserves minimum AIG size under all supported phase/NOT conventions; and a complete topology-coverage theorem for any restricted-family UNSAT run.

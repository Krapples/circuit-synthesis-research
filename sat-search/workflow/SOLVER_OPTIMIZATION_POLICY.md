# SynSat solver experiments and default promotion

This policy governs outside suggestions, solver option experiments, encoding changes, pruning rules, and proposals to change SynSat defaults.

It governs configuration and pruning choices inside SynSat. It does not rank SynSat and Percy as
synthesis engines or rank PySAT CDCL backends. Use the scope-matched engine and backend evidence in
[SEARCH_WORKFLOW.md](SEARCH_WORKFLOW.md) for those choices; whole-engine timings and fixed-formula
backend timings answer different questions.

The repository-level research strategy is set by `AGENTS.md`: use SynSat as the primary research
solver wherever its CNF interface and required capabilities fit, and retain external solvers for
comparisons, independent validation, or justified fallbacks. That default-backend choice is not a
claim of universal performance superiority. The promotion gates below apply to SynSat's internal
reduction, restart, and pruning options; they do not override the user-authorized backend strategy.

## Scope and roles

Luna MUST turn each suggestion into a specific change and a measurable hypothesis. The experiment record MUST pin the circuit model, gate basis and costs, complete truth table or partial care rows, and any fixed prefix. It MUST say whether each job decides a fixed budget, uses an exact or at-most bound, or searches for the minimum. A result applies only to the scope tested and justified.

Luna MUST compare the candidate with the incumbent configuration for the proposed use. The record MUST identify both revisions, builds, flags, targets, budgets, seeds and stopping rules. Preserve frozen configurations and results. When a proposal depends on an opt-in feature, test it against that feature’s baseline first. A default proposal MUST also compare the configuration that would ship with the current default.

Luna selects the scope within the user-assigned task and records its exact model and budget. Sol reviews new pruning arguments and their soundness; Luna performs implementation, experiments, witness and certificate checks, records, and integration. Neither a tool suggestion nor a performance result authorizes a default change by itself. The evidence grade follows `AGENTS.md` and the independent checks below.

## Correctness and evidence

Before opt-in deployment, Sol MUST review the affected invariants. An encoding or pruning change MUST establish that every admitted solution decodes to a legal circuit and that every satisfiable instance retains a representable solution under the claimed model, promise, prefix and budget. A solver-only change MUST identify the solver invariants it affects and exercise those paths in targeted correctness checks. Feature combinations MUST stay disabled until reviewed and tested together.

Luna MUST independently check every reported SAT witness against the original instance, including the gate cost, fixed prefix and all care rows. Record UNSAT as solver-only unless an independent checker validates a proof or another exact certificate for that decision. A claimed minimum requires a checked witness and independently checked exclusion of smaller circuits under the stated budget semantics. A timeout leaves the decision open. Any invalid witness, invalid proof, or disagreement in verdict for the same instance MUST block deployment until resolved.

## Experimental design and scheduling

A pilot SHOULD change one factor and use at least three targets from distinct families with two matched seeds per target. Predeclare the target-budget jobs used to diagnose the change and the full searches used to assess it. Match the time and memory caps, solver and cube worker counts, hardware class and instrumentation. Measure full-search elapsed time from setup through the configured stopping condition. Record completion and timeout counts, aggregate CPU time and peak memory, alongside diagnostic counters such as conflicts and watcher fetches. Report fixed-budget and full-search results separately.

Luna SHOULD run independent pairs concurrently within the applicable thread and memory limits. Count cube workers and solver threads toward the thread budget, and retain at least 20% of the memory available to the benchmark at launch as headroom. Keep both members of each pair under comparable resource conditions and balance incumbent-first and candidate-first order across pairs. Record actual concurrency, worker settings, placement and timing. Use serial alternating pairs on a quiet host when shared-resource contention cannot be matched, when measuring isolated latency, or when a timing result is close enough to a promotion threshold that noise could change the decision.

A promising pilot SHOULD receive a broader repeat when it improves full-search completion or elapsed time, or shows a repeatable fixed-budget improvement with a plausible path to affecting full searches. A counter reduction by itself supports investigation. Every repeat MUST state the question it answers, and the record MUST retain negative results and timeouts.

## Deployment and promotion

A candidate MAY remain opt-in after correctness review when its benefit is limited to a named workload, the broader effect is uncertain, or the default gates are unmet. Reject a candidate for deployment if a correctness defect remains unresolved. Reject it for default promotion when the broader evaluation shows a reproducible regression or fails to establish either benefit below.

For default promotion, Luna MUST run the applicable frozen suite and a held-out suite with at least 24 targets across at least four relevant families. The held-out targets MUST be reserved before tuning. Use at least three prespecified matched seeds per target and retain the historical stopping rule for direct comparisons with frozen results. A default covering additional semantics, such as partial care or fixed prefixes, MUST have corresponding correctness and performance coverage. Sol MUST review the results for each scope proposed for deployment.

Both suites MUST meet these regression gates:

- No new crashes, out-of-memory failures, invalid witnesses or verdict disagreements.
- No drop in total full-search completions on either suite. Every target completed on a majority of incumbent seeds MUST still complete on a majority of candidate seeds.
- No family’s mean penalized full-search time may exceed 110% of the incumbent’s. Use elapsed time for a completed run and twice the time cap for an incomplete run.

In addition, the candidate MUST meet one of these benefit gates:

- **More full-search completions.** Across the two suites, at least three additional targets achieve majority-seed completion, spanning at least two families and including at least one held-out target. Any new completion credited toward the gate MUST have a checked SAT witness or independently checked UNSAT evidence for every decisive obligation of that full search.
- **Faster full searches.** On each suite, the paired geometric mean elapsed-time ratio for runs completed by both configurations MUST be at most 0.90, and mean penalized full-search time MUST improve by at least 5%. Use at least 12 jointly completed targets across three families per suite. A one-sided 95% upper confidence bound for the paired elapsed-time ratio, resampling targets with their seeds kept together, MUST be below 1.00. Candidate-only completions with unchecked decisive UNSAT obligations receive the incomplete-run penalty for this gate.

Luna MUST preserve the raw measurements, checks, configurations and promotion calculations. Sol MUST approve the exact configuration and scope before a default changes.

## Current application

The signed reconvergence rule remains opt-in: its current 72-target, single-seed run solved fewer
targets than frozen v1. The selected-budget blocking-literal and TieredLbd gains warrant broader
repeats, but the pilot did not improve full-search completion. No SynSat-internal option defaults
change until the promotion gates above are met. The user-authorized strategy of using SynSat as the
first research backend for applicable CNF work is governed by `AGENTS.md` and does not promote any
internal pruning or reduction option.

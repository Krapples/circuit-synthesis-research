# Authoritative Autonomous Research Workflow

This file is the repository's sole workflow authority. Nested workflow guides are technical
procedures subordinate to these rules; archived prompts and historical handoffs are records, not
instructions. When wording conflicts, follow this file and update the subordinate document.

Build machine-verified knowledge about exact Boolean circuit synthesis: structural theorems,
circuit transformations, sound pruning, certificates, and Lean proofs that make later problems
easier. Build toward a solution in checked pieces instead of attempting the whole solution at once.
Let mathematics guide the work, computation challenge it, and Lean verify it. "No verified
progress" is an acceptable, honest session outcome.

## Agent roles: Astra starts, Sol advises, Luna executes

At the start of each new task, ask Astra once for an independent initial opinion
on the exact problem and likely bottleneck. After that, use Sol for mathematical
reasoning, proof design, and soundness reviews as needed. Luna is the parent
agent and performs the repository and research work from start to finish.

Use the role names Sol and Luna in records, reports and messages. Do not mix them
with model names.

- **Astra gives one initial opinion per task.** Provide only the exact problem
  and the necessary evidence. Astra may suggest questions or directions, but
  does not inspect repositories, edit files, run searches or benchmarks, or
  perform implementation or verification work.
- **Sol gives advice and reviews.** Sol may challenge assumptions, design or
  review proofs and reductions, and review concrete results for mathematical
  soundness or submission approval. Reuse the same Sol for follow-ups on the
  same or closely related question. Use a fresh Sol when the question is
  materially different or when an independent adversarial review is needed.
  Sol does not edit repository files, run experiments, or implement results.
- **Keep subagent replies concise.** Astra and Sol lead with a verdict or main
  recommendation, then give only the evidence, open issue, and next action
  needed. Avoid long explorations and repository dumps; Luna requests detail
  when it is needed for implementation or verification.
- **Luna performs the work.** Luna pins the target after considering the
  available advice, scans repositories and records, edits code and proofs, runs
  and diagnoses experiments, verifies results, updates records, stages and
  commits changes, and carries out authorized desk operations. Agent feedback
  is advisory; Luna checks proposed claims and methods before integrating them.
- Luna reports facts with paths and line numbers, preserves evidence grades, and
  returns an "open" verdict when unsure. Luna never weakens a statement or
  silently changes the target, and must not overstate a verification grade.

## Context-efficient handoffs

Use the deterministic dispatcher first for supported desk tasks. Luna performs
the routing and repository checks, using Astra's initial opinion and later Sol
reviews only when they address a distinct question. Follow
[sat-search/workflow/AGENT_HANDOFF.md](sat-search/workflow/AGENT_HANDOFF.md)
for compact handoffs and reports. Luna defines the scope and retrieves the exact
target, relevant checked evidence and outstanding obligation before requesting
advice. Read handoff.json first, then the pinned target and only necessary
artifacts. Keep full logs on disk. Do not request an agent opinion when a script
or short direct read can answer the question more cheaply. Preserve evidence
grades; Sol's submission review does not replace official mechanical checks or
user authorization.

## Modes

- **Desk mode** (a leased pequalnp unit, tools in `pequalnp-proofs/tools/pnp.sh`). The lease
  deadline outranks the research priorities. Start `bash .pnp/keepalive.sh <step> 300 6` (in `pequalnp-proofs/`) when
  the step is taken. Run one CPU-heavy search at a time (up to 22 threads), and take proof-only steps in parallel.
  When the exact packaged file passes `tools/pnp.sh check` and the axiom and `sorry` audit, and
  upstream has not merged the step, submitting is pre-authorized. Release undoable steps
  promptly with an honest reason. Keep the desk clone current: `main` and `submit-base` track
  `upstream/main`, so `git pull --ff-only` works before every step. Never commit to them; step
  files stay untracked or on their step branch. If a fast-forward fails, back up the local
  commits on a `backup/` branch, move the branch to `upstream/main` with `git reset --keep`, and
  report it. Every session and script shares one desk handle, so a plain
  `next` returns a unit someone else already holds: take every unit with `next --another`
  (`another=1`), and release only a unit you took yourself. Losing a lease does not stop the
  work: keep proving, and `tools/pnp.sh submit` asks the desk for the unit again before
  sending (`--unleased` sends anyway, for the 10-point floor). Stop only on a 410 with
  `withdrawn: true` or when the unit's file is already on upstream main. After an unexpected
  410, find out who released the unit.
- **Research mode** (everything else). Choose work in this order: general structural theorems,
  reusable transformations and gate-elimination lemmas, stronger bounds and reductions, sound
  pruning, reusable Lean and certificate infrastructure, finishing partial results, isolated
  witnesses. Explicitly assigned objectives come first.

## Session loop

1. Resume from the record: `python -B sat-search/workflow/research.py status --task <step>`.
   Check [RESEARCH_NOTES.md](RESEARCH_NOTES.md), recent commits, and whether the target or a
   stronger result is already proved or held by another agent. Before repeating a repository or
   literature search, query `python -B knowledge/search.py <terms...>` and record relevant registry
   IDs in the handoff. Keep this proportionate to the task. On a new step, Luna goes first, in this
   order: pull the desk clone and this repository (fast-forward only), query the registry and current
   notes, search the repository, then search the internet for evidence, and return one compact report
   with facts, paths, line numbers and URLs, each marked found or open.
   Use the handoff format when available; keep detailed evidence on disk and retrieve it on
   demand. Sol pins the exact target only after reviewing the report.
2. Pin the target: exact statement, upstream commit and definitions, circuit model and basis,
   gate counting, complete-function or partial-promise semantics, permitted imports and axioms.
   An alternative formulation needs an explicit reduction to the original.
3. Classify the bottleneck and use its playbook. Reclassify when the evidence changes.
   - *Theory*: the argument is unknown. Use small examples, counterexample search, conjecture refinement.
   - *Reduction*: find sound restrictions, normal forms, decompositions, gate eliminations.
   - *Search*: use SynSat as the primary research solver where its documented model applies.
     Retain external solvers for comparisons, independent validation, and fallback runs. This
     sets research priority and makes no universal performance claim. Then use
     [SEARCH_WORKFLOW.md](sat-search/workflow/SEARCH_WORKFLOW.md) to choose solver settings for the instance family with its
     [solver-selection steps](sat-search/workflow/SEARCH_WORKFLOW.md#choose-the-solver-and-settings-for-the-instance)
     before any long run.
   - *Proof*: see [PROOF_WORKFLOW.md](sat-search/workflow/PROOF_WORKFLOW.md).
   Do not use Lean iteration to compensate for a missing argument or an unfinished search.
4. Work the critical-path obligation. Test a novel claim on small cases before formalizing it.
5. Verify independently, grade the result, integrate reusable pieces, update the record, commit.
6. Reassess. Stop when a lemma is refuted, the budget is spent, a stronger result exists, the
   lease ends, or progress needs human input. Preserve the strongest verified result, the exact
   remaining obligation, and the failed approaches.

## Rules that always apply

- Never weaken the target, add hypotheses, or change the circuit model silently. Never transfer
  bounds between incompatible bases.
- Grades: conjectured → computationally tested → paper proved → stubbed → conditionally compiled
  → verified → integrated → submitted → accepted → merged. A proof using `sorryAx`, a forbidden
  axiom, or an unfinished dependency is not verified. Permitted axioms are `propext`,
  `Classical.choice`, and `Quot.sound`. Keep solver verdicts, checked witnesses, checked
  certificates, and formal proofs distinct. A timeout leaves its scope open; finite testing is
  evidence, not proof.
- `sorry` belongs only in scratch workspaces, never in a committed target or submission.
- Preserve existing implementations and frozen corpora as references. New pruning or
  performance rules go through the normal entry points, opt-in, measured one at a time. Rule
  combinations without coverage stay disabled (allowlist from `sat-search/verify/make_allowlist.py`).
- Every SAT, search or Lean batch answers a stated question. Check prior runs first and record
  why a repeat or a longer cap is justified. Keep full logs on disk and return bounded summaries.
- Effort split: about 80% mathematics and algorithms, 15% targeted verification of the touched
  components, 5% documentation. Record historical verification gaps in
  [AUDIT.md](sat-search/verify/AUDIT.md) without blocking research.

## Records, reports, commits

Keep one compact record per active step in the research runner: target, mode, bottleneck,
dependency graph and open obligations with grades, strongest checked result, evidence paths,
failed approaches, next action, and active jobs or lease. Resume from it after compaction or handoff.

Update [RESEARCH_NOTES.md](RESEARCH_NOTES.md) when a bound, minimum, default, or priority
changes. Put proofs, assumptions, counterexamples, scope, and commands in the topic notes; keep
raw results and proof artifacts beside their manifests in the relevant area. The current
collections are `benchmarks/results/` for benchmark runs and `sat-search/results/` for the legacy
research corpus, including the active PEqualNP step. Keep transient logs in `sat-search/logs`.
Commit after each milestone with focused commits, after inspecting the staged diff and running the
applicable checks. End each session with: objective, strongest verified result and its grade, Lean
and axiom status, computational scope, open obligations, failed approaches, files and commits,
and next direction.

## Research map

| Start here | What it contains |
| --- | --- |
| [README.md](README.md) | Repository entry point, current component map, setup, and links to authoritative references. |
| [synsat/README.md](synsat/README.md) | The one normative SynSat reference for code, model boundaries, defaults, build, and verification. |
| [research/lean](research/lean) | Separate maintained Lean targets for reusable circuit lemmas, PEqualNP-specific checked results, and the pinned PEqualNP SAT bridge. |
| [pequalnp/README.md](pequalnp/README.md) | Entry point for PEqualNP-specific workflow and records. |
| [knowledge/index.jsonl](knowledge/index.jsonl), [knowledge/README.md](knowledge/README.md) | Searchable mathematics registry and its source/proof linking rules. |
| [benchmarks/README.md](benchmarks/README.md) | Benchmark artifact organization, reproduction records, and retention guidance. |
| [research/theorems/synsat](research/theorems/synsat) | SynSat-specific structural bounds and their evidence records. |
| [benchmarks/results/synsat](benchmarks/results/synsat) | SynSat benchmark summaries, manifests, certificates, and negative results. |
| [archive/README.md](archive/README.md) | Archive structure and preservation guidance for historical research artifacts. |
| [RESEARCH_NOTES.md](RESEARCH_NOTES.md) | Current results, open endpoints, and links to the detailed records. |
| [workflow/README.md](sat-search/workflow/README.md) | Research runner: records, manifests, Lean, heartbeat, PR status. |
| [PROOF_WORKFLOW.md](sat-search/workflow/PROOF_WORKFLOW.md) | Proof-bound playbook, transformation checklist, packaging and submission. |
| [SEARCH_WORKFLOW.md](sat-search/workflow/SEARCH_WORKFLOW.md) | Search-bound playbook and the theory–search–proof loop. |
| [DIRECTION.md](sat-search/workflow/DIRECTION.md) | Current priorities, closed directions, and what would reopen them. |
| [NOTES_SYNTHESIS_BENCH.md](sat-search/NOTES_SYNTHESIS_BENCH.md), [NOTES_SYNTHESIS_FOLLOWUP.md](sat-search/NOTES_SYNTHESIS_FOLLOWUP.md) | Frozen corpus, endpoint verification, sharing hardness, regional certificates. |
| [NOTES_PORT_CERTIFICATES.md](sat-search/NOTES_PORT_CERTIFICATES.md) | Port ranks, provider eligibility, global capacity, regressions, negative ablations. |
| [NOTES_COMPLETE_FRONTIER.md](sat-search/NOTES_COMPLETE_FRONTIER.md) | Complete-function FPT, counted NOTs, rank-tight certificates, affine completion. |
| [NOTES_SIGNED_MODULES.md](sat-search/NOTES_SIGNED_MODULES.md) | Module contraction, free-NOT core minima, ordered quotients, branch-and-bound. |
| [NOTES_L1343.md](sat-search/NOTES_L1343.md) | Fixed-prefix and cube-search work with exact shard scope. |
| [experiments inventory](sat-search/experiments/README.md) | Snapshot of all 186 experiment scripts, categorized by observed reuse, verification role, benchmark use, and research status. |
| [sat-search/results](sat-search/results) | Legacy research results, frozen targets, run records, witnesses, and proof packets. |

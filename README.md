# Circuit synthesis research

This repository develops and checks reusable mathematics for exact Boolean circuit synthesis. It
contains formal proofs, independently checked certificates, computational experiments, benchmark
records, and PEqualNP-specific work. Each result remains tied to its exact circuit model, basis,
cost, promise, and evidence grade.

## Start here

- [AGENTS.md](AGENTS.md) is the sole workflow authority for research, desk work, verification,
  evidence grades, and repository changes.
- [Current research notes](RESEARCH_NOTES.md) summarize established results, open endpoints, and
  priorities.
- [SynSat reference](synsat/README.md) is the normative guide to the solver's supported model,
  build, interfaces, defaults, and verification boundaries.
- [PEqualNP research entry](pequalnp/README.md) indexes PEqualNP-specific workflows and records.
- [Mathematics registry](knowledge/index.jsonl) is the searchable registry of internal results and
  external sources. Its [guide](knowledge/README.md) documents retrieval and validation;
  `python knowledge/search.py <terms...>` searches it deterministically.
- [Research direction](sat-search/workflow/DIRECTION.md) records current priorities and closed
  directions.

## Repository map

| Location | Contents |
| --- | --- |
| `synsat/` | Maintained SynSat source, synthesis interfaces, tests, and certificate tools. Experimental options are documented as such in its reference. |
| `synsat/experiments/` and `sat-search/experiments/` | Experimental prototypes and benchmark drivers; a measured experiment does not promote a feature or solver default. |
| `research/` | Internal theorem records and research notes, including SynSat mathematics. |
| `research/lean/` | Separate Lean targets for reusable circuit lemmas, PEqualNP-specific checked results, and the pinned PEqualNP SAT bridge. |
| `knowledge/` | The internal and external mathematics registry, source bibliography, topic index, and searchable evidence. |
| `benchmarks/README.md` | Benchmark artifact organization, reproduction records, and retention guidance. |
| `benchmarks/results/` | Benchmark runs grouped with their manifests, input cases, and associated proof certificates; general theorem records live under `research/`. |
| `sat-search/workflow/` | Research runner and technical workflows for search and proof tasks. Root policy remains in `AGENTS.md`. |
| [`sat-search/experiments/README.md`](sat-search/experiments/README.md) | Inventory of 182 research scripts, their observed reuse, checks, benchmarks, prototypes, and archive status. |
| `pequalnp/` | PEqualNP-specific workflow entry point and pointers to active and historical records. |
| `sat-search/results/pequalnp/` | PEqualNP-specific targets, witnesses, certificates, and run manifests. |
| `archive/` | Historical research and provenance records. Archived workflow prompts are records, not active instructions. |
| `archive/README.md` | Archive structure and preservation guidance for historical research artifacts. |
| `external/` | External baseline and reference material; consult its local notes for provenance and license scope. |

## Results so far

See [RESEARCH_NOTES.md](RESEARCH_NOTES.md) for the current results and open obligations, including
the desk-step summary, benchmark corpus, and reusable formal bounds. Exact PEqualNP statements and
scopes are collected in [NOTES_DESK_STEPS.md](sat-search/NOTES_DESK_STEPS.md). Cross-family
benchmark scope and endpoint grades are recorded in the [benchmark notes](sat-search/NOTES_SYNTHESIS_BENCH.md)
and [follow-up audit](sat-search/NOTES_SYNTHESIS_FOLLOWUP.md). The historical graph results remain
available through those current records; the former one-page graph summary is not treated as a
current source of solver preferences.

## Setup

Start with [AGENTS.md](AGENTS.md), then use the workflow and build instructions for the component
being studied. Run commands from the repository root. The research scripts require Python 3.11 or
later; the environment and vendored SAT dependencies are described in the
[research workflow guide](sat-search/workflow/README.md#environment-and-lean-projects). SynSat's
C++ build and test commands are in its [reference](synsat/README.md#build). The Lean project is in
[`research/lean/`](research/lean/), with separate `CircuitLemmas`, `PEqualNPResearch`, and
`SatBridge` targets; build them with Lake using the pinned toolchain.

Use SynSat as the primary research solver where its documented model applies. Retain external
solvers for comparisons, independent validation, and fallback runs. This workflow priority makes
no universal performance claim. Solver and setting choices still depend on the instance family and
encoding; use the measured selection process in
[SEARCH_WORKFLOW.md](sat-search/workflow/SEARCH_WORKFLOW.md#choose-the-solver-and-settings-for-the-instance).

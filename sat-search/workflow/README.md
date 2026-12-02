# Research workflow

Use [the SynSat solver experiment and default-promotion policy](SOLVER_OPTIMIZATION_POLICY.md)
when evaluating solver suggestions, planning ablations, or proposing a default change.

## PEqualNP dispatcher

`dispatch.py` is a bounded solving backend for a configured PEqualNP checkout.
The same command is available as `research.py dispatch`. Run live dispatch in
the environment supported by the official PEqualNP scripts, with the pinned
Lean toolchain, authenticated `gh`, Node, Bash, Python, and the SynSat shared
library. The SAT stage uses the existing ctypes adapter and the PySAT formula
utilities. See the [authoritative SynSat reference](../../synsat/README.md).

```text
python -B sat-search/workflow/dispatch.py --desk ../pequalnp-proofs --kind search --workers 22 --seconds 60
python -B sat-search/workflow/research.py dispatch --record local-desk-record.json --kind refute
```

The first command fast-forwards the desk checkout and runs the official
`pnp.sh next --another`. Use `--unit` for a specific unit or `--limit` for a
bounded series of acquisitions. A run stops at the first verified package,
when the desk has no work, or when lease ownership or release is uncertain.
The worker argument is a ceiling. The current backend uses one SynSat
worker, with a separate cap for the SAT stage, the local build, and the
official verifier. The second command reads the same JSON shape the official
tool writes. It can generate a candidate offline with status
`prepared-unchecked`.

| Desk kind | Current automated statement fragment |
|---|---|
| `search` | Single-output one-hot rectangle and one/two-lit existence templates, with the exact upstream `Monotone2` or `FanInTwo` model. |
| `value` | The same upper-bound templates with one bound placeholder support zero. A rectangle bound also supports one when a construction succeeds and Lean rules out zero gates. Higher minima require additional formal lower-bound evidence. |
| `refute` | Universal equality of literal masks over a concrete `Fin` domain. A differing bit gives a Lean proof of the recorded proposition's negation. |
| `prove` | The supported existence templates and universal finite mask equalities. |
| `cut` | Recognized as a desk category. Generation requires a supported official reduction workflow and a proof of the decomposition. |

For circuits, the dispatcher tries a previously verified witness, projections,
constants, and a construction on the promise rows before invoking SynSat.
Every candidate is simulated independently on all those rows. The SAT encoding
uses one gate per slot and the upstream interpretations of missing wires and
constants. A solver UNSAT result leaves the formal obligation open. The live
circuit bridge checks definition source hashes against the audited upstream
revision `bbfe488b0803a516339933705139477f5168475b` before solving.

Live verification requires the `pnp.sh check` receipt for the candidate's bytes
and an acceptance from `check-lean.mjs` for the exact recorded proposition or
its negation. Windows Node cannot spawn the official checker's POSIX
`tools/bin/lake` launcher directly. Use a supported POSIX runtime for live
verification. The offline mode works with Windows Python and SynSat.

Packages, evidence, checker logs, and SAT worker time are under
`.research/dispatch`. Each completed attempt also writes a compact
`handoff.json` with the suggested next role, pinned target reference and
evidence status. Use [AGENT_HANDOFF.md](AGENT_HANDOFF.md) to prepare a bounded
Luna report for Sol; this does not launch agents or change lease behavior. The runner's `status --task <unit>` shows the associated
progress record. Verified circuit witnesses can be reused under another
compatible budget and still pass independent simulation and the official
checker. On a verified package, the dispatcher leaves the checked proof in
the desk checkout and returns the lease. Sol reviews the package before
running the official `pnp.sh submit <unit>`, which manages lease acquisition
and the upstream merge check. Submit from a desk checkout with only the
packaged proof changed. The dispatcher reports zero submissions in its own
metrics. Submission throughput requires subsequent official submission data.

Run commands from the repository root with Python 3.11 or later. The SAT adapter uses the
existing `cube_search.py` and independent `verify/manifest.py`. The administrative commands use
the existing authenticated `gh`, Git, and pinned Lean installations.

## Start or resume a research step

```powershell
python -B sat-search/workflow/research.py status --task L-meta-4653
python -B sat-search/workflow/research.py record --task L-meta-4653 --kind lean_checked --scope 'PG(2,4), monotone, OR-only budget 103, independent centers' --summary 'Lean checked the independent-center lower bound of 104 OR gates.' --open-obligation 'Prove the bound with unrestricted centers.' --next 'Analyze the forest projection.' --artifact sat-search/results/pg4_or_4653/README.md
```

Check the topic notes and previous evidence before proposing a run. Give each batch a decision to
inform and use an analytical bound or an independent small check to narrow the search when
possible. Add `--job` for active run IDs, `--lease-state` for a redacted status, and `--metrics`
for a JSON measurement record when available. Useful measurement fields include model calls,
uncached input tokens, output tokens, tool-result bytes, and verified progress. Use an existing
baseline and leave unavailable fields empty or null. Record the scope and strongest checked
result at meaningful milestones and link durable evidence from `RESEARCH_NOTES.md`. Local
`.research` survives context compaction. Keep archival proofs and reproducible records under
`sat-search/results` for handoffs to other machines.

## Environment and Lean projects

The research Lean project is `research/lean`. It has separate `CircuitLemmas`, `PEqualNPResearch`,
and `SatBridge` targets. Its `lean-toolchain` pins Lean 4.36.0,
`lakefile.toml` pins Mathlib and the PEqualNP source revision, and `lake-manifest.json` locks the
transitive dependency commits. The PEqualNP dependency uses the upstream Git repository and its
`lean/` subdirectory; no sibling checkout or machine-specific environment file is required.

Install the core SAT Python dependency from the repository root before running search or import
checks:

```powershell
python -m pip install -r sat-search/requirements.txt --target .scratch-sat
```

Optional `networkx` and `numpy` dependencies are only needed by selected analysis and experiment
scripts; keep them out of the core SAT environment unless those scripts are being run.

From the repository root, build the three libraries independently:

```powershell
Push-Location research/lean
lake build CircuitLemmas
lake build PEqualNPResearch
lake build SatBridge
Pop-Location
```

For a standalone file that imports the project libraries, run Lean through Lake from the project
directory so it receives the toolchain and dependency paths:

```powershell
Push-Location research/lean
lake env lean CircuitLemmas/Basic.lean
lake env lean PEqualNPResearchAxioms.lean
lake env lean SatBridge.lean
Pop-Location
```

Lake stores checkouts and build products in the ignored `research/lean/.lake/` directory. After
changing a dependency declaration, run `lake update <package>` from `research/lean`, review the
manifest diff, and commit the updated lockfile. Routine builds should use the committed manifest
without updating dependencies. The pinned Mathlib project can populate its compiled cache with
`lake exe cache get` from this directory when needed.

Earlier Windows validation used a generated `.leanpath` containing absolute paths into one local
PEqualNP checkout and manually assembled `LEAN_PATH` values. That setup has been retired; the file
is removed and must not be regenerated. The historical details remain in the archived
[2026-11-24 handoff](archive/HANDOFF_2026-11-24.md) for provenance, not as current build
instructions. Use the Lake commands above for new checks.

Other environment details carried over from the archived handoff:

- **Python:** python-sat is vendored in `.scratch-sat/`, which `cube_search.py` and
  `verify/reference.py` add to `sys.path`. Run scripts with plain `python`.
- **Concurrent edits:** other agents may leave uncommitted edits in the tree. Stage only your own
  files. When a file has someone else's edits, patch the index (`git apply --cached`) and test the
  staged state in a clean `git worktree` before committing.
- **Desk keepalive:** `pequalnp-proofs/.pnp/keepalive.sh`, run from `pequalnp-proofs/` as
  `bash .pnp/keepalive.sh <step> 300 6`.
- **Workers:** the CPU has 24 threads. Use up to 22 worker threads in total, with one CPU-heavy
  search at a time; split single-threaded work by case or by first gate so the threads stay busy.
  Launch each job in the background with per-item progress in `sat-search/logs/`.
- **Stopping jobs on Windows:** never wrap a Python Pool in `timeout`, which orphans workers. Stop a
  job by its task ID, then list Python processes and kill your own leftover `spawn_main` workers by
  explicit PID. Strip `\r` from PowerShell output before piping PIDs to `taskkill`.
- **Coverage guard:** `cube_search.py` refuses rule combinations without coverage unless given
  `--allow-unverified`. The verification harnesses pass it in order to test new combinations;
  research runs stay on the allowlist. After adding coverage, regenerate it with
  `python verify/inventory.py && python verify/make_allowlist.py`.

## Run a bounded experiment

`research-batch/1` manifests contain a `decision` and a `jobs` list. Use
[smoke-batch.json](smoke-batch.json) as a whole-graph example. Every job has a unique `id` and
declares its scope, worker and memory estimates, and timeout policy. Start with a diagnostic
cap. The `timeout` fields are `initial`, `maximum`, and optional `factor` (default 2). On a
later invocation the runner records the previous open attempt and raises the cap up to the
ceiling. Review prior output before that invocation. Use `--repeat-reason` for an intentional
rerun with a completed record or exhausted cap. A cache entry with missing evidence requires
an explicit reason before replacement.

```powershell
python -B sat-search/workflow/research.py run sat-search/workflow/smoke-batch.json --workers 22
```

- `kind: cube` accepts `n`, `edges`, `size`, `basis` (`monotone` or `general`), optional `solver`
  and optional Boolean `symmetry` in `query`. This is the solver's whole-graph exact-total-gate
  model with essential inputs. It does not encode OR-only budgets, pinned gates, disconnected
  circuit padding, prescribed vertex roles, partial labels, or specialized pruning scopes.
- `kind: command` accepts literal `argv`, optional workspace-relative `cwd`, and `query`
  metadata. Use it for scoped solver jobs or another reusable experiment command. Set `cache`
  to `true` for deterministic commands and list all effective source, input, configuration and
  runtime files in `inputs`. Declare relevant non-secret variables in `environment_keys`.
  Keep credentials out of experiment arguments, inputs, and output. Generic command success is
  execution evidence. Verify and record its mathematical result with the scoped checker.
- `canonicalize graph.json` takes `n`, `edges`, and optional string `colors` and returns the
  vertex map. Exact canonicalization may fall back to the original labeling at its search
  bound. The cache can then miss equivalent labelings while keeping results sound. A graph cache
  hit retains its original evidence and records the current input map in `jobs.jsonl`. Translate
  primary-input references back through the inverse map and independently check a witness before
  using it under the original labels. Internal gate references stay as recorded.
- The run ledger reserves CPU slots and estimated memory across batches sharing the default
  state directory. Worker slots default to the lesser of 22 and available CPUs. Use `--workers`
  and `--memory-mib` to set budgets for the machine and specify job `workers` and `memory_mib`
  for unusual workloads. Memory reservations are admission estimates. Record measured peak RSS
  separately when comparing memory. The verification allowance and graceful shutdown can add
  time beyond the solver cap.

The default output is one JSON summary with wall time, summed job and solver-cube times,
duplicate counts, timeout rate, and up to three bounded actionable excerpts. `--verbose` adds
per-job console records. Each batch directory contains its manifest metadata, `jobs.jsonl`, and
`summary.json`. Each attempt directory holds `request.json`, `result.json`, complete `stdout.log`
and `stderr.log`, and the available solver and verification evidence. Terminal entries keep
their original scope and grade. `verified_sat` requires independent witness evaluation.
`solver_unsat` records a complete solver verdict at rule-dependent evidence grade. A timeout,
interruption, or incomplete search leaves its scope open. Cache hits do not change any of these
grades. The runner does not import historical experiments. Consult the
[experiments inventory](../experiments/README.md) for the file map and documented coverage before
scheduling fresh experiments. Partial output is retained, with no automatic carry-over
of cube exclusions. For long studies use individually bounded, independently checked shards.

### Observe phases inside a search

Use [supervise.py](supervise.py) for an in-process Python or native-library
search whose call can block past its internal checks. Pass independent
`Job` records and a module-level worker to `run_jobs` from a guarded
`__main__` entry point. The worker accepts `report`, returns a result
dictionary, and can publish phase snapshots before blocking calls.
The parent emits case starts, flushed heartbeats, results, and separate
wall-limit and worker-error events. It terminates only the worker it
started. Use [run_logged](common.py) when the command starts a subprocess
tree. [L18065](../results/l18065/README.md) shows an integration.

With `sat-search` on the import path:

```python
from workflow.supervise import Job, run_jobs


def worker(report, instance):
    report("encoding", phase={"name": "encoding"})
    encoding = build_encoding(instance)
    report("solving", phase={"name": "solving"})
    return {"verdict": solve(encoding)}


if __name__ == "__main__":
    jobs = [Job("pilot", (instance,), {})]
    raise SystemExit(run_jobs(jobs, worker, workers=1, wall=20, heartbeat=2))
```

Record budget, phase, row and round counts, and the last available
solver counters in the snapshot. A heartbeat confirms the parent is
responsive and identifies the phase the worker entered. Counters remain
at their last sampled values during a blocking call. Record encoding,
solve and witness-evaluation times, and distinguish wall limits, solver
limits, verdicts, and worker errors in result data.

Run independent jobs in a background terminal or command session and retrieve the summary when
needed. For PowerShell, from the workspace root:

```powershell
New-Item -ItemType Directory -Force .research | Out-Null
Start-Process -FilePath (Get-Command python).Source -ArgumentList '-B','sat-search/workflow/research.py','run','sat-search/workflow/smoke-batch.json','--workers','22' -WorkingDirectory $PWD.Path -WindowStyle Hidden -RedirectStandardOutput .research/batch.out -RedirectStandardError .research/batch.err -PassThru
```

Use distinct redirect names for concurrent launches. A normal interrupt stops new scheduling,
asks the cube process to stop, and uses a bounded process-tree shutdown when necessary. After
an abrupt runner exit, `recover <attempt> --reason '…'` can retire a reservation on its original
host after recorded processes exit. Confirm the old worker tree is gone first. The command
preserves raw output and records an interrupted attempt.
Windows process-cleanup diagnostics go to `cleanup.log` beside the job's unchanged command
streams. A Lean timeout summary identifies the time limit and includes any available tool output.

## Keep administration separate

```powershell
python -B sat-search/workflow/research.py lean research/lean --source research/lean/AxiomsCheck.lean --timeout 90
python -B sat-search/workflow/research.py lean .research/one-junk-upstream/lean --source sat-search/chatgpt_handoff/lean/OneJunkErase.lean --strict --timeout 120
python -B sat-search/workflow/research.py lean research/lean --module CircuitLemmas --timeout 300
python -B sat-search/workflow/research.py pr 22538 --watch
python -B sat-search/workflow/research.py normalize path/to/selected-source.lean
python -B sat-search/workflow/research.py checkpoint path/to/selected-source.lean
```

- `lean` records the toolchain and Lake lockfiles and uses the project's incremental `.lake`
  dependencies. `--source --strict` treats warnings as errors, records the source SHA-256, and
  checks all declarations reported by the source's `#print axioms` commands against
  `propext`, `Classical.choice`, and `Quot.sound`. Put `#print axioms` on each target theorem.
  Missing or unexpected axiom reports fail the strict check. `lean-result.json` and
  `axioms.json` are kept alongside the command logs. Match the reported hash to the staged
  theorem source before committing. Keep Lake's caches in their matching workspace
  and use the official checker, permitted dependencies, axiom restrictions, and exact submitted
  commit verification for project submissions.
- Start `heartbeat <private-lease-file>` in a background terminal for a new lease, once per step.
  It checks upstream STOP, retries transient failures, and records redacted renewals separately
  from research results. Use an already healthy watcher for an active lease. The local stop file
  is `<step>.heartbeat-stop` beside the lease file. After a crash, check the lock's host and PID
  before removing a stale lock and restarting. Keep lease files private and use the project
  rules for claiming, submitting and releasing steps.
- `pr` queries project PRs through the authenticated CLI, stores selected metadata and bot
  verdicts, and emits only state changes in watch mode. Acceptance and merge are separate states.
- `checkpoint` normalizes the explicit text paths to UTF-8 with LF, stages them, and saves the
  staged diff and its whitespace check. Review the diff before using `--message` to create a
  focused local commit. The project submission and push workflow remains explicit.

## Proof checks for promised circuits

- Check the exact evaluator at its boundary. Account for nullary and unary gates,
  repeated or missing operands, and outputs that name inputs. Compare the definitions
  in the pinned checker against the local checkout whenever a bridge depends on them.
- State the reduction from the original circuit model independently of its finite exclusions.
  On a monotone promise, project required positive and negative rows onto candidate supports.
  Ordered pairs certify that a support is essential or that a proposed decomposition is
  impossible. Use explicit witnesses or a small kernel-computed finite check for these facts.
  The [L-meta-20754 proof packet](../results/promise_5x5_20754/README.md) extends this method
  to a reverse gate trace and records the exact scope of the finite checks.
- Audit the submitted theorem's transitive axioms in a separate local replay.
  In Lean 4.36.0, a successful `bv_decide` incorporates compiled certificate evaluation
  through a generated axiom. Its LRAT trace remains computational evidence. The
  kernel replay should report only permitted axioms. Keep the local `#print axioms`
  commands outside any submitted file.
- An accepted one-hot example first establishes the evaluator and deletion properties,
  then uses the instance's small combinatorial checks and a shared-gate charge.
  An accepted reduction splits out whether the original output is an input wire.
  [Strict-AND proof](https://github.com/open-goat/pequalnp-proofs/pull/37899)
  [Output-wire reduction](https://github.com/open-goat/pequalnp-proofs/pull/37153)

Run the workflow regressions with `python -B -m unittest discover -s sat-search/workflow -p 'test_*.py' -v`.

The initial Windows validation used the existing 22-worker backend and Lean 4.36.0. The smoke
batch independently verified one two-gate path witness and reused it for the relabeled path
(1.328 s wall, 1.253 s summed job time, zero timeouts). After the runner changes, a cache-only
pass skipped both completed test entries in 0.022 s. The existing `AxiomsCheck.lean` completed
through the Lake wrapper in 33.676 s. The project PR check independently reported PR #22538 as
open with intake acceptance. The existing L-meta-4653 heartbeat continued throughout. Model
call, uncached-token, and tool-result-byte totals were unavailable for this milestone.

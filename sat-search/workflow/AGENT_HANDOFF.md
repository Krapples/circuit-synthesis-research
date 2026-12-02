# Sol–Luna handoff

Use the existing dispatcher before spending model tokens on a supported desk
unit. The dispatcher is the deterministic execution layer, Luna the research
and implementation layer, and Sol the mathematical decision and review layer.
These are roles, not model identifiers. Do not spawn a model merely to run a
script or read a short known file.

## Loop

1. Luna pins the objective and scope from the user-assigned task and active
   record. Live desk acquisition follows the authorization and lease rules in
   `AGENTS.md`; no second lease watcher may act on a dispatcher-owned lease.
   Sol reviews the exact mathematical target after Luna assembles the evidence
   packet.
2. Luna runs the dispatcher or replays a sanitized saved record offline. Check
   prior research before running an expensive new experiment. The dispatcher
   writes result.json, target.json and handoff.json per attempt.
3. Read handoff.json first. For a supported deterministic path, use the
   scripts and stop at the existing review/verification gate. For a Luna
   route, retrieve only the exact relevant definitions, prior results,
   accepted lemmas and first actionable error. Run bounded tests only when
   they answer an outstanding question.
4. Luna resolves routine implementation, proof-template and retrieval
   obligations. Escalate unexpected counterexamples, unsoundness, conflicting
   evidence, an exhausted strategy (three substantive proof failures), or a
   missing mathematical argument to Sol.
5. Sol reads the exact pinned target (not a paraphrase), checks the evidence
   necessary for the decision, then states one next obligation with scope,
   deliverable and stopping condition. Luna implements and tests it.
6. Sol reviews novel arguments and the exact verified package before
   submission. Follow PROOF_WORKFLOW.md and the official tools. No routing
   suggestion authorizes a lease, changes a grade, or submits a proof.
7. Record reusable lemmas, successful strategies and counterexamples through
   the existing research runner; promote repeatable work into scripts.

## Compact report

From the research repository root (replace the path with the actual attempt):

    python -B sat-search/workflow/handoff.py .research/dispatch/<run>/<attempt>/result.json

For Luna's follow-up, save a local luna.json beside the attempt with this
shape (illustrative only):

    {
      "findings": ["Lemma X, path:line; applies under hypothesis H; checked scope ..."],
      "failed": ["Budget k: timed out; no lower bound; see result.json"],
      "obligation": "State the exact missing implication.",
      "next": "Investigate restriction lemma X under hypothesis H.",
      "needs_sol": true
    }

Then generate a packet:

    python -B sat-search/workflow/handoff.py .research/dispatch/<run>/<attempt>/result.json --report luna.json

Send Sol the packet, not the full logs. The report has a 4800-character
budget (not a fixed token count), at most eight findings and eight failed
approaches of 400 characters each, and two 600-character obligation/action
fields. Use artifact references for overflow. The packet points to the
verbatim target and records its digest; never compress away hypotheses,
basis, gate costs, promise semantics or proof polarity. Exact statement and
essential evidence take precedence over the context budget. Do not include
lease IDs, secrets, private environment variables or raw logs in reports.

## Routing and stop conditions

The machine-generated route is advisory. A verified package goes to Sol for
review; solver-only UNSAT and invalid witnesses go to Sol without being
upgraded to a theorem. Classification, routine Lean errors, and open search
diagnostics go to Luna. A prepared offline package needs official
verification, not an automatic submission. Unknown status, missing target,
duplicate work or uncertain lease/STOP state holds live actions; recover or
reconcile before continuing. Respect the existing upstream stop policy and
never adopt another session's lease. Offline mathematical work can be
considered separately under the existing research rules.

Keep full artifacts on disk, load just this workflow and the active record
when needed, and reuse one Luna session for closely related tasks. A single
short source read is cheaper than delegation. Track combined model calls,
uncached input/output tokens and verified results where available; do not
invent savings when measurements are missing.

The handoff tool does not launch agents, perform model calls, acquire or
release leases, run Lean, change evidence grades, or submit work. The agent
host supplies Luna and Sol. Existing dispatcher behavior is unchanged.

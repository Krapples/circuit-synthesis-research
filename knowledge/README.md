# Mathematics registry

`index.jsonl` is the searchable registry for both internal repository mathematics and reviewed
external results. It joins exact claim statements and scope to their evidence grade, code, Lean
declarations, result artifacts, and source records. The root [`AGENTS.md`](../AGENTS.md) defines the
workflow and the evidence-grade vocabulary.

## Search and validate

Run searches from the repository root with Python 3.11 or later:

```powershell
python -B knowledge/search.py "support" --type internal --grade verified
python -B knowledge/search.py "module contraction" --type internal
python -B knowledge/search.py "monotone KW" --type external
python -B knowledge/validate.py
```

Search scans every field, including statements, model assumptions, implementation paths, Lean
declaration names, result files, source IDs, and review status. `--type` selects internal claims or
external literature, `--grade` selects an AGENTS evidence grade, and `--limit` bounds the result
count. Results sort by descending term frequency and then stable record ID.

The validator checks unique IDs, bibliography and related-entry links, note paths, implementations,
Lean modules and declaration names, result artifacts, and every source-sidecar ID. Internal paths are
repository-root-relative. External entries retain their established `path` convention relative to
`knowledge/`.

## Registry structure

| Record type | Registry fields | Detailed evidence |
|---|---|---|
| Internal claim | Exact `statement`, `model`, `assumptions`, `limit`, AGENTS `evidence_grade`, implementation paths, Lean declarations, evidence artifacts, source IDs, and related claim IDs | The primary `path` plus linked proof, result, certificate, and manifest files |
| External literature | Existing source-grounded `title`, assumptions, limits, source IDs, result summary, and the original `status` preserved verbatim | Topic papers, review records, bibliography records, and `*.sources.jsonl` sidecars |

External literature `status` describes the source review and its reported scope; it is not a local
proof grade. The registry does not infer an AGENTS grade from a publication venue, abstract, or
full-text review. Mathematical correctness evidence, publication/review status, and novelty remain
separate classifications in the linked literature notes and sidecars. A source paper does not become
a locally verified theorem merely by appearing in the registry.

## Literature navigation

- [`TOPIC_INDEX.md`](TOPIC_INDEX.md) summarizes the reviewed topic areas and their open boundaries.
- [`RESEARCH_FRONTIER.md`](RESEARCH_FRONTIER.md) records current literature coverage and next
  research questions.
- [`bibliography.jsonl`](bibliography.jsonl) is the normalized source catalog, keyed by persistent
  identifiers. The per-paper and per-review `*.sources.jsonl` files retain source-level review scope,
  versions, publication facts, and provenance.
- [`papers/`](papers/) and [`reviews/`](reviews/) contain theorem statements, source locations,
  proof ideas, model-transfer limits, and critical audits. [`archive/`](archive/) retains historical
  literature records.
- [`research_queue.json`](research_queue.json) tracks bounded literature passes and unresolved
  coverage; a completed batch does not imply a topic is exhaustive.

The registry consolidates retrieval. It does not replace topic notes, Lean source, manifests,
certificates, solver logs, or historical records. Keep each claim's exact model and basis attached;
do not transfer bounds across incompatible circuit models.

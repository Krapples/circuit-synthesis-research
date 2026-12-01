# Circuit synthesis literature knowledge base

Compact, source-grounded notes for established mathematics that may affect this repository's
exact Boolean circuit synthesis work. The local records separate (i) mathematical correctness,
(ii) publication/review status, and (iii) novelty relative to repository work.

## Use

- Browse [topic index](TOPIC_INDEX.md) for topic summaries and review status; critical independent
  assessments live in [`reviews/`](reviews/).
- Search the deterministic local index with `python knowledge/search.py <terms...>`.
- Validate JSONL registries, duplicate IDs, indexed source resolution, and note paths with
  `python knowledge/validate.py`.
- Each indexed record points to a topic note and bibliography entry. `bibliography.jsonl` is the
  deduplicated source ledger keyed by DOI/arXiv/persistent URL; per-batch source JSONL sidecars in
  `papers/` and `reviews/` retain detailed review manifests and aliases. Notes label full-text review
  separately from metadata or abstract-only review.
- Frontier and batch progress: [research frontier](RESEARCH_FRONTIER.md).

## Four-level knowledge map

| Level | Contents | Start here |
|---|---|---|
| 1. Sources | Persistent identifiers, versions, publication status, review depth, and source URLs; source PDFs are linked rather than copied unless retention is permitted. | [`bibliography.jsonl`](bibliography.jsonl) and per-review `*.sources.jsonl` sidecars |
| 2. Detailed evidence | Definitions, theorem statements, hypotheses, proof ideas, page references, model-transfer limits, and bounded search trails for individual sources or audits. | [`papers/`](papers/) and [`reviews/`](reviews/) |
| 3. Consolidated mathematics | Cross-paper definitions, strongest applicable theorems, algorithms, limitations, corrections, and open questions, with redundant summaries compressed. | [`TOPIC_INDEX.md`](TOPIC_INDEX.md), topic papers, and [`RESEARCH_FRONTIER.md`](RESEARCH_FRONTIER.md) |
| 4. Deterministic retrieval | Compact theorem/technique entries optimized for exact, repeatable lookup by terms; every entry points to evidence and states assumptions and transfer limits. | [`index.jsonl`](index.jsonl), via `python knowledge/search.py <terms...>` |

Keep the three classifications independent at every level: mathematical correctness evidence,
publication/review status, and novelty relative to the repository. A full-text review is not an
independent proof or a local formal verification. A bounded no-hit search is not evidence of
originality. The queue records partial coverage and unresolved work rather than treating one
source batch as topic completion.

## Scope policy

Topic batches stay bounded. Do not promote a paper's statement beyond the assumptions and model
read in its source. Preserve superseded notes and results as history; consolidate the active topic
summary without deleting the evidence.

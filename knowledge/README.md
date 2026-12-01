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

## Scope policy

Topic batches stay bounded. Do not promote a paper's statement beyond the assumptions and model
read in its source. Preserve superseded notes and results as history; consolidate the active topic
summary without deleting the evidence.

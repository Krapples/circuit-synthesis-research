# Historical archive

The archive preserves material that has been superseded in the current workflow or moved out of
maintained code. Archived files provide research history and provenance; they do not override
[`AGENTS.md`](../AGENTS.md), the normative [SynSat reference](../synsat/README.md), current topic
records, or the [mathematics registry](../knowledge/README.md).

## Collections

| Location | Preserved material |
| --- | --- |
| [`workflows/`](workflows/) | Superseded root-level Luna prompts and workflow documents. They remain available for provenance; active policy is in `AGENTS.md`. |
| [`synsat/`](synsat/) | Earlier implementation notes, audits, and reports retained after SynSat code and its normative reference moved to `synsat/`. |
| [`pequalnp/L-meta-524/`](pequalnp/L-meta-524/) | The historical CEGAR script moved byte-for-byte from `.scratch-sat`, plus the original Lean proof source that did not compile against the pinned dependency. The maintained kernel-checked theorem is linked from `pequalnp/README.md`; hashes and the compile failure are recorded in the archive README. |
| [`ARTIFACT_RETENTION.md`](ARTIFACT_RETENTION.md) | Bounded duplicate-artifact audit, preservation rationale, reproducible hash-group scan, and explicit exclusions. |

Older handoff records remain under `sat-search/chatgpt_handoff/` because their local provenance
and research claims are linked from current records. Their index distinguishes historical
handoffs from active workflow instructions. Preserve unique theorem statements, negative
results, proof attempts, certificates, and reproducibility artifacts when archiving; use a pointer
or a provenance note when an active path changes.

The active leased PEqualNP step under `sat-search/results/pequalnp/` is not historical and remains
in place while the step is live.

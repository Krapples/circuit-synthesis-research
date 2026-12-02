# Artifact retention audit

## Scope and decision

This is a bounded byte-identity audit of the legacy `sat-search/results/` corpus, with the
handoff replay pairs and active PEqualNP controls recorded separately. The checked result set
contains **21 duplicate groups outside `sat-search/results/pequalnp/`**: 16 in the active,
untracked portfolio pilot and five in older result areas. A separate comparison found nine
small replay pairs (212–718 bytes) shared between `chatgpt_handoff/` and `results/`. Three
active PEqualNP groups were excluded from consolidation. No artifacts were removed, rewritten,
or replaced by links.

Identical bytes do not make these paths interchangeable. Portfolio files encode target, run role,
solver/CEGAR round, and input-vs-instance provenance; result manifests and capture records refer
to those names. The regional-cover files are indexed under separate budget labels, and handoff
replays preserve a second historical path. The PEqualNP artifacts are active research work.
Removing copies would break or obscure these references and provenance, including negative
results and proof-certificate records.

## Twenty-one result artifact groups

The 16 pilot groups below were observed under the workspace-local path
`sat-search/results/sat_solver_portfolio_pilot_20261202/`. The pilot remains active user work and
is untracked; its raw files, manifest, and comparison table are not part of this consolidation
change or guaranteed in later clones. The hashes below preserve the bounded audit observation.
Identical CNFs remain under their distinct case, trace-round, and instance roles.

| Group | Bytes | SHA-256 | Identical paths relative to the pilot directory |
|---|---:|---|---|
| P01 | 17 | `e78eb858cfc756097d89bc504bb48af34e9c4e560777d5f241e7796da2d5b18c` | `docker/mallob-model-comparator-07-below-k7.txt`; `docker/mallob-model-graph-01-below-k7.txt`; `docker/mallob-model-hypergraph-07-below-k6.txt` |
| P02 | 85003 | `55d99d4c2b85ba4c1988c7306e9b27f1895bd8b4d0509cbb8f20fe4494778030` | `inputs/comparator-07-below.trace.k7.round0000.cnf`; `inputs/graph-01-below.trace.k7.round0000.cnf`; `inputs/hypergraph-07-at-minimum.trace.k7.round0000.cnf` |
| P03 | 99526 | `16b024ef61a353e8b7b0ad2240bd07bb15668fc978beed8109fa7f865cf4628b` | `inputs/comparator-07-below.trace.k7.round0001.row1.cnf`; `inputs/graph-01-below.trace.k7.round0001.row1.cnf`; `inputs/hypergraph-07-at-minimum.trace.k7.round0001.row1.cnf` |
| P04 | 114049 | `9351e3243a33c50dc4700291363a6a35a0fc9e048b0e666c09b3df4a837a49be` | `inputs/comparator-07-below.trace.k7.round0002.row2.cnf`; `inputs/graph-01-below.trace.k7.round0002.row2.cnf`; `inputs/hypergraph-07-at-minimum.trace.k7.round0002.row2.cnf` |
| P05 | 386041 | `5171dad6125d3c432355695c71bcb6fe3353af442e4deafc95783d53ce17b6f2` | `inputs/hypergraph-07-below.k6.cnf`; `inputs/hypergraph-07-below.trace.k6.round0031.row31.cnf`; `instances/hypergraph-07-below-k6.cnf` |
| P06 | 576397 | `27d7f05728404e0a25161626bfd53199dec9bc51de3a70a5629d32d7b2ceed30` | `inputs/comparator-07-below.k7.cnf`; `inputs/comparator-07-below.trace.k7.round0031.row31.cnf`; `instances/comparator-07-below-k7.cnf` |
| P07 | 576402 | `7f8fcd498418871dc269da41fa9223526a8f11501a44a2f70c624f59bf12fe2c` | `inputs/graph-01-below.k7.cnf`; `inputs/graph-01-below.trace.k7.round0031.row31.cnf`; `instances/graph-01-below-k7.cnf` |
| P08 | 124395 | `7a0c17facc87413a3302950752eaad4a6ebd94e541dee67c067702923eba0c1d` | `inputs/comparator-07-at-minimum.trace.k8.round0000.cnf`; `inputs/graph-01-at-minimum.trace.k8.round0000.cnf` |
| P09 | 129499 | `be53e3d708045254f0be545d6c834cf4bfcbaacd15e5d6cdd61ebc13745ad0c6` | `inputs/graph-01-below.trace.k7.round0003.row3.cnf`; `inputs/hypergraph-07-at-minimum.trace.k7.round0003.row3.cnf` |
| P10 | 139397 | `bb4f6d1304dc1075303685d2cf5906d806e34f149791109c1a2305fafca36e27` | `inputs/read-once-07.trace.k4.round0031.row31.cnf`; `instances/read-once-07-k4.cnf` |
| P11 | 144023 | `c9e4337a4c9d5bd0f929fc2590f4c12a22b5390b70b61bb210fb6c4458636324` | `inputs/graph-01-below.trace.k7.round0004.row4.cnf`; `inputs/hypergraph-07-at-minimum.trace.k7.round0004.row4.cnf` |
| P12 | 145201 | `785e6ddeb60e6a185acee6b33dc7883cfc82b12d43e74b80ae8c509e48e90794` | `inputs/comparator-07-at-minimum.trace.k8.round0001.row1.cnf`; `inputs/graph-01-at-minimum.trace.k8.round0001.row1.cnf` |
| P13 | 166007 | `1eacf2e9f8156a1b81fcf8e56bb1873d69f4df8084f52ab5aeb36ff260dd542c` | `inputs/comparator-07-at-minimum.trace.k8.round0002.row2.cnf`; `inputs/graph-01-at-minimum.trace.k8.round0002.row2.cnf` |
| P14 | 576414 | `2c3f1e7f44222619877296f05634ab1e27f03b9bbb3a25325e297d3f5102f5e4` | `inputs/hypergraph-07-at-minimum.trace.k7.round0031.row31.cnf`; `instances/hypergraph-07-at-minimum-k7.cnf` |
| P15 | 821573 | `82945e4dc2f9bbc0d8c81435c28263ef9bd60a73ebcfc9b0f7914d893e5463c2` | `inputs/comparator-07-at-minimum.trace.k8.round0031.row31.cnf`; `instances/comparator-07-at-minimum-k8.cnf` |
| P16 | 821578 | `285f3aa24e661e744586a82021d9c777e50223bc08065a21f3befc9feec90f97` | `inputs/graph-01-at-minimum.trace.k8.round0031.row31.cnf`; `instances/graph-01-at-minimum-k8.cnf` |

Five more duplicate groups occur elsewhere in legacy results. The regional-cover record files
link the same CNF/proof packets under different budget labels; the captured model traces belong
to two different target IDs. Those labels and references are evidence and remain intact.

| Group | Bytes | SHA-256 | Identical paths |
|---|---:|---|---|
| R01 | 24375 | `44f5ac41d6656860d7ae81b845ef80bc80cea07adbebe62183a9b4c0b0bd158b` | `sat-search/results/regional_cover_proofs/random-monotone-10-b10-baseline-r2-2-2.cnf.gz`; `sat-search/results/regional_cover_proofs/random-monotone-10-b11-baseline-r2-2-2.cnf.gz` |
| R02 | 837 | `8895e197cfe804a8a1477fc2e0d681944835a89ef63aadbbec3e25905a7a37d8` | `sat-search/results/regional_cover_proofs/random-monotone-10-b10-baseline-r2-2-2.drup.gz`; `sat-search/results/regional_cover_proofs/random-monotone-10-b11-baseline-r2-2-2.drup.gz` |
| R03 | 228349 | `b0d22caa413b42c4d10ada815967c3a80119c7b59b35854b6c79ab5c91fbfe85` | `sat-search/results/regional_cover_proofs/comparator-09-b11-baseline-r2-2-2-2-2.cnf.gz`; `sat-search/results/regional_cover_proofs/comparator-09-b12-baseline-r2-2-2-2-2.cnf.gz` |
| R04 | 33257 | `0171e09f5aa21069e16747e5d19d4b21cce24e5bcdafb63661f1e4cfa3917332` | `sat-search/results/regional_cover_proofs/comparator-09-b11-baseline-r2-2-2-2-2.drup.gz`; `sat-search/results/regional_cover_proofs/comparator-09-b12-baseline-r2-2-2-2-2.drup.gz` |
| R05 | 858 | `6fab661f142d5a39f7cfc9682074dc14e07a4978303c87abb778c5d399f2574c` | `sat-search/results/restriction_certificates/trace_models/trace_1669_8.models.jsonl`; `sat-search/results/restriction_certificates/trace_models/trace_6996_8.models.jsonl` |

Regional packet references are in [`regional_cover_independent_checks.jsonl`](../sat-search/results/regional_cover_independent_checks.jsonl),
[`regional_cover_original_random11.jsonl`](../sat-search/results/regional_cover_original_random11.jsonl),
[`regional_cover_comparator09_11.jsonl`](../sat-search/results/regional_cover_comparator09_11.jsonl),
and [`regional_cover_comparator09_12.jsonl`](../sat-search/results/regional_cover_comparator09_12.jsonl).
The trace pair is named with its separate targets in
[`capture_records.jsonl`](../sat-search/results/restriction_certificates/capture_records.jsonl).

## Handoff/result replay pairs

Each handoff copy is byte-identical to the corresponding result replay, but the two paths serve
different record locations. Keep both so dated handoffs and result-local references remain
reproducible.

| Bytes | SHA-256 | Result path = handoff path (relative to `sat-search/`) |
|---:|---|---|
| 212 | `58fb377478f958812010808734417229f588ec9a5f7e15b19e0d26a128abe25b` | `results/quadratic_witness/deterministic_replay.txt` = `chatgpt_handoff/deterministic_quadratic_replay.txt` |
| 213 | `1069b8c4ed45bb3407b91c10a4527a41bad27c4d3ba1b7c7fa9cb83ad957cdee` | `results/quadratic_witness/affine_replay.txt` = `chatgpt_handoff/affine_witness_replay.txt` |
| 315 | `ceda27ccf25f50d067f40b893f84f1f423a6ecbc47f1c9a58dc7e3f9be756ab6` | `results/cubic_cluster_hub/cluster_replay.txt` = `chatgpt_handoff/cubic_cluster_replay.txt` |
| 343 | `91600f108955fead5cc1fd4e78b0b0eb66c74c2ff2ea3bde30a509a6a2cd0b1d` | `results/sparse_quadratic_routing/cubic_component_replay.txt` = `chatgpt_handoff/cubic_component_replay.txt` |
| 352 | `260cc2c832c45081b83f8711f28652ef022e3851b4998708983d1f3c84f9f1be` | `results/cubic_cluster_hub/joint_replay.txt` = `chatgpt_handoff/joint_witness_control_replay.txt` |
| 359 | `7d7d1db380afe2b047ebbe95f2d4f3b59ff3a198cbc11fdc5441827b9370839e` | `results/quadratic_witness/compression_replay.txt` = `chatgpt_handoff/quadratic_witness_replay.txt` |
| 473 | `a4c721e966e3de7079818feeb7ec2f8458210104f5aba888952dc1a62f3a0577` | `results/cubic_cluster_hub/hub_replay.txt` = `chatgpt_handoff/cubic_hub_replay.txt` |
| 504 | `59e396ff222983eb75d39677a662bf08aae38fcee91f0241809fe7e08836a667` | `results/sparse_quadratic_routing/cubic_neighborhood_replay.txt` = `chatgpt_handoff/cubic_neighborhood_replay.txt` |
| 718 | `2db40d77b98eca4ba253f45779e5676a1a92c7f083ed142cf688c7bc900b256e` | `results/quadratic_witness/permutable_replay.txt` = `chatgpt_handoff/permutable_andreev_replay.txt` |

## Active PEqualNP groups left untouched

The bounded pass excluded the active PEqualNP result tree. These three duplicate groups were
called out separately and remain untouched:

1. Identical smoke CNFs (`sat-search/results/pequalnp/L-meta-124788/{smoke,atmost-smoke,atmost-smoke2}.cnf` and `synsat-integration-smoke/{glucose42-unsat,synsat-unsat}.cnf`; 126 bytes, SHA-256 `2ae9e4cf66ab61d9efccc6fdd97f981f2aa02f66ec4ce3ca851ed002e5e5e477`).
2. Identical smoke DRUP files (`sat-search/results/pequalnp/L-meta-124788/{smoke,smoke2,atmost-smoke,atmost-smoke2}.drup` and `synsat-integration-smoke/{glucose42-unsat,synsat-unsat}.drup`; 3 bytes, SHA-256 `13bf7b3039c63bf5a50491fa3cfd8eb4e699d1ba1436315aef9cbe5711530354`).
3. Identical live17 CNFs (`sat-search/results/pequalnp/L-meta-124788/live17.cnf` and `live17-maplecm.cnf`; 1,052,114 bytes, SHA-256 `3b7fc6d77d2f282fd6667c0278a7205be5a6e7471e2acefc59750b7e0b9614d2`).

These active files are evidence for ongoing target-specific work. Their duplicate bytes do not
license deleting a named solver/result artifact. The scope also excludes later or operational
artifacts outside the enumerated result paths; this report is not a current whole-tree dedup pass.

## Reproduction method and limits

From the repository root, recursively enumerate files under `sat-search/results/`, excluding
`sat-search/results/pequalnp/` and zero-byte files. Stream each file through SHA-256 in fixed
1 MiB chunks, group by `(byte length, full SHA-256)`, and report groups with at least two paths.
The following Python snippet reproduces the 21 result-set groups. Separately hash the nine
explicit handoff/result replay pairs and the three excluded active PEqualNP groups. No newline
normalization, decompression, JSON parsing, filename normalization, or certificate rechecking is
part of this equality test.

```python
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

root = Path("sat-search/results")
groups = defaultdict(list)
for path in root.rglob("*"):
    if not path.is_file() or path.stat().st_size == 0:
        continue
    rel = path.relative_to(root)
    if rel.parts[0].lower() == "pequalnp":
        continue
    digest = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    groups[(path.stat().st_size, digest.hexdigest())].append(rel.as_posix())

for (size, digest), paths in sorted(groups.items()):
    if len(paths) > 1:
        print(size, digest, *sorted(paths), sep="\n  ")
```

This is an artifact identity report, not a semantic equivalence proof or repository-wide cleanup
approval. It does not scan `.research` state, ignored build/vendor outputs, `external/` mirrors,
operational logs, or files added after this bounded snapshot. Large files were hashed as streams;
individual logs were not opened beyond their filenames or manifest references. A repeated hash
should trigger a reference/provenance review before any later consolidation.

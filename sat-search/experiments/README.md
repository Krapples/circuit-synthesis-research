# Experiments inventory

## Scope

This is an inventory snapshot of **186 tracked Python scripts** in `sat-search/experiments/` on
2026-12-02. It classifies files by observed names, module docstrings, static Python imports, and
nearby result/topic references. It is not a claim that a script is maintained, verified, enabled
by default, or safe to move. Untracked files and generated results are outside this inventory.

The [workflow guide](../workflow/README.md) states that the research runner does not import
historical experiments; this tree has no established maintained plugin interface. Most scripts
are standalone historical or bounded research jobs. A shared import does not by itself promote a
script to maintained code. Ambiguous files stay in the prototype category below.

## Categories and confidence

| Category | Count | Confidence and evidence |
|---|---:|---|
| Benchmark harness candidates | 2 | **Low** that either is a maintained runner. Their docstrings describe a generic solver benchmark and a single benchmark job, but neither has a current workflow caller, manifest, or maintained-code entry point. |
| Shared research modules | 47 | **Medium** that the listed modules are reused: the static import scan found at least one caller. This is caller evidence, not a stable API or verification grade. |
| Regression, check, audit, replay, and summary scripts | 76 | **Medium** from naming/docstrings and some documented callers. They are standalone scripts; this inventory does not claim that CI runs every one. |
| One-off benchmark/search/research prototypes | 60 | **Low to medium**. Bounded purpose, target-specific names, or lack of reuse; keep classified as prototypes unless a maintained entry point and coverage are established. |
| Superseded/archive material | 1 | **High**: the file identifies itself as an archived L-meta-1343 replay driver. |

The tree contains no high-confidence, central maintained benchmark runner based on this audit.
`bench/bench.py` and `bench/bench_job.py` are the only generic harness pair, and remain
**candidates**, not promoted workflow tools. `bench.py` launches its sibling `bench_job.py`,
which in turn imports `fano_search` and `mono_shard`. `bench_job.py` now resolves the documented
`.scratch-sat` dependency path from the repository root. This portability repair does not promote
the pair to a maintained workflow entry point; its callers and run manifests still require review.
Its external solver defaults are retained for the historical comparison profile and do not
override the current SynSat-first research strategy in `AGENTS.md`. The path repair passed Python
compilation, `bench.py --help`, and an import check confirming `pysat` resolves from this
repository's `.scratch-sat`; the legacy benchmark itself was not reproduced in this cleanup.

## Import and documentation evidence

Static AST inspection found these material dependency edges. The paths are exact relative to the
repository root; importability is one reason to defer moves until callers and path setup are
updated.

| Shared experiment module | Observed caller evidence |
|---|---|
| `sat-search/experiments/certify_synthesis.py` | Imported by [`sat-search/verify/evidence.py:31`](../verify/evidence.py#L31), `sat-search/verify/test_evidence.py:7`, `synsat/tests/test_proof_auto.py:32`, `synsat/tests/test_synsat.py:33`, `synsat/tests/test_synthesis_frontend.py:21`, `synsat/experiments/bench_aig_npn4.py:34`, and the L18065 result verifiers. [`sat-search/verify/AUDIT.md:104`](../verify/AUDIT.md#L104) records its RUP-checking role; lines 177–179 summarize finite SynSat coverage using it. |
| `sat-search/experiments/synthesis_cases.py` | Imported across synthesis checks and benchmarks, plus [`sat-search/results/l18065/check_prefix_cofactors.py:19`](../results/l18065/check_prefix_cofactors.py#L19) and [`compare_complete.py:21`](../results/l18065/compare_complete.py#L21); it supplies the shared small-case corpus. |
| `sat-search/experiments/signed_bound_compare.py` | Imported by [`sat-search/baselines/run_baselines.py:361`](../baselines/run_baselines.py#L361) and research probes including module, phase, and regional runs. This is broad reuse of experimental code, not proof it is an API. |
| `sat-search/experiments/certificate_decomposition.py`, `certificate_rank.py`, `monotone_frontier.py` | Imported by multiple certificate checks and the L18065 result verifiers, including [`check_prefix_cofactors.py:13`](../results/l18065/check_prefix_cofactors.py#L13), [`compare_complete.py:13`](../results/l18065/compare_complete.py#L13), and [`verify_rank_preflight.py:8`](../results/l18065/verify_rank_preflight.py#L8). The L18065 [result README](../results/l18065/README.md) and [rank preflight record](../results/l18065/RANK_PREFLIGHT.md) describe the associated corpus and checked outputs. |
| `sat-search/experiments/regional_certificate_cnf.py` | Imported only for certificate modes in [`sat-search/theory/ordered_quotient_core.py:27`](../theory/ordered_quotient_core.py#L27). This is a mode-specific dependency crossing the experiments/theory boundary, not an unconditional import. |
| `sat-search/experiments/regional_completion_check.py` | Used by [`sat-search/theory/regional_block_completion.py:419`](../theory/regional_block_completion.py#L419) only in the `__main__` command-line path, after adding `experiments/` to `sys.path`; it is not imported by the theory module's normal library path. |
| `sat-search/experiments/l18065_synth.py`, `l18065_sweep.py`, `ao2_restriction_bounds.py` | The L18065 result scripts import these modules. See the L18065 [result README](../results/l18065/README.md), [rank preflight](../results/l18065/RANK_PREFLIGHT.md), and [RESEARCH_NOTES.md](../../RESEARCH_NOTES.md). |
| `sat-search/experiments/regional_synthesis.py`, `regional_search.py`, `regional_deadline.py`, `antichain_search.py`, `port_certificates_check.py` | Representative direct consumers: `regional_synthesis.py` is imported by `antichain_search.py`, `certificate_decomposition.py`, `cograph_formulas_check.py`, `distinction_circuits.py`, `joint_regional_synthesis.py`, and `regional_search.py`; `regional_search.py` by `antichain_search.py`, `regional_search_check.py`, `regional_synthesis_check.py`, and `synthesis_bench.py`; `regional_deadline.py` by `bounded_multiplicity_replay.py`, `cache_key_probe.py`, `certificate_replay.py`, and `regional_certificate_check.py`; `port_certificates_check.py` by `layout_projection_check.py`, `provider_capacity_check.py`, and `regional_certificate_check.py`. All caller paths in this row are relative to `sat-search/experiments/`. Topic context is in `sat-search/NOTES_L1343.md`, `sat-search/NOTES_PORT_CERTIFICATES.md`, and `sat-search/NOTES_SIGNED_MODULES.md`. |

The workflow text says historical experiments are not imported by the research runner and asks
users to check documented coverage before scheduling a repeat. This inventory is the file map for
that instruction, not an instruction to rerun any batch. Target status, evidence grade, and prior
run scope remain in the linked notes and result manifests.

## Tracked files by category

Every path below is relative to the repository root. Names in the same code block share the
printed prefix. Category assignment is for navigation only; in particular, a checker imported by
another checker remains a checker, and an imported prototype does not become maintained code.

### Benchmark harness candidates — low confidence of maintenance

- `sat-search/experiments/bench/bench.py`
- `sat-search/experiments/bench/bench_job.py`

### Shared research modules — static import evidence

```text
sat-search/experiments/additive_sat_weight.py
sat-search/experiments/affine_completion.py
sat-search/experiments/antichain_search.py
sat-search/experiments/ao2_restriction_bounds.py
sat-search/experiments/audit_synthesis.py
sat-search/experiments/certificate_compatibility.py
sat-search/experiments/certificate_decomposition.py
sat-search/experiments/certificate_rank.py
sat-search/experiments/certify_synthesis.py
sat-search/experiments/cograph_formulas.py
sat-search/experiments/complete_frontier.py
sat-search/experiments/consistent_network.py
sat-search/experiments/distinction_circuits.py
sat-search/experiments/distinction_rectangles.py
sat-search/experiments/interface_coloring.py
sat-search/experiments/joint_regional_synthesis.py
sat-search/experiments/l1343_accept2.py
sat-search/experiments/l1343_case_b_deeper_prefix.py
sat-search/experiments/l1343_case_b_solver_probe.py
sat-search/experiments/l1343_deeper_prefix.py
sat-search/experiments/l1343_split14.py
sat-search/experiments/l18065_sweep.py
sat-search/experiments/l18065_synth.py
sat-search/experiments/label_formulas.py
sat-search/experiments/mixed_sat_bound.py
sat-search/experiments/monotone_frontier.py
sat-search/experiments/native_differential.py
sat-search/experiments/nonmonotone_bench.py
sat-search/experiments/one_sharing_corpus.py
sat-search/experiments/percy_like_benchmark.py
sat-search/experiments/phase_budget_compare.py
sat-search/experiments/phase_first_layout.py
sat-search/experiments/rank_tight_family.py
sat-search/experiments/regional_absorption.py
sat-search/experiments/regional_certificate_cnf.py
sat-search/experiments/regional_cover_stress.py
sat-search/experiments/regional_deadline.py
sat-search/experiments/regional_search.py
sat-search/experiments/regional_synthesis.py
sat-search/experiments/signal_network.py
sat-search/experiments/signed_bound_compare.py
sat-search/experiments/subtree_formulas.py
sat-search/experiments/synthesis_bench.py
sat-search/experiments/synthesis_cases.py
sat-search/experiments/synthesis_followup.py
sat-search/experiments/twocolor_completion.py
sat-search/experiments/witness_import.py
```

### Regression, check, audit, replay, and summary scripts

```text
sat-search/experiments/additive_weight_check.py
sat-search/experiments/andreev_projection_check.py
sat-search/experiments/antichain_search_check.py
sat-search/experiments/bound_check.py
sat-search/experiments/bounded_multiplicity_replay.py
sat-search/experiments/cert_check.py
sat-search/experiments/certificate_rank_check.py
sat-search/experiments/certificate_replay.py
sat-search/experiments/cograph_formulas_check.py
sat-search/experiments/complete_frontier_check.py
sat-search/experiments/conditional_counter_check.py
sat-search/experiments/conditional_counter_replay.py
sat-search/experiments/consistent_network_test.py
sat-search/experiments/coupled_reader_audit.py
sat-search/experiments/cubic_cluster_hub_check.py
sat-search/experiments/cubic_witness_modulator_check.py
sat-search/experiments/deep_prefix_check.py
sat-search/experiments/determinism_check.py
sat-search/experiments/distinction_circuits_check.py
sat-search/experiments/distinction_rectangles_check.py
sat-search/experiments/essential_binary_bound_check.py
sat-search/experiments/exact4_check.py
sat-search/experiments/excess_restriction_check.py
sat-search/experiments/external_upper_check.py
sat-search/experiments/feature_quotient_check.py
sat-search/experiments/fork_fixed_point_check.py
sat-search/experiments/formulaports_check.py
sat-search/experiments/hard_incidence_degree_check.py
sat-search/experiments/hybrid_ladder_check.py
sat-search/experiments/identical_cnf_replay.py
sat-search/experiments/interface_check.py
sat-search/experiments/label_formulas_check.py
sat-search/experiments/layout_projection_check.py
sat-search/experiments/lazy_certificates_check.py
sat-search/experiments/mixed_rank_cuts_check.py
sat-search/experiments/mixed_rank_cuts_replay.py
sat-search/experiments/native_cofactor_check.py
sat-search/experiments/optional_occurrence_check.py
sat-search/experiments/orientation_check.py
sat-search/experiments/partial_ordered_check.py
sat-search/experiments/partial_reduce_check.py
sat-search/experiments/pequalnp_fanout_check.py
sat-search/experiments/pequalnp_graph_check.py
sat-search/experiments/port_certificates_check.py
sat-search/experiments/provider_capacity_check.py
sat-search/experiments/provider_certificates_check.py
sat-search/experiments/quadratic_witness_check.py
sat-search/experiments/region_order_symmetry_check.py
sat-search/experiments/regional_algebra_check.py
sat-search/experiments/regional_certificate_check.py
sat-search/experiments/regional_completion_check.py
sat-search/experiments/regional_order_check.py
sat-search/experiments/regional_padding_check.py
sat-search/experiments/regional_search_check.py
sat-search/experiments/regional_synthesis_check.py
sat-search/experiments/residual_directed_check.py
sat-search/experiments/residual_filter_check.py
sat-search/experiments/restriction_counter_replay.py
sat-search/experiments/restriction_replay.py
sat-search/experiments/robust_identifier_layout_check.py
sat-search/experiments/sat_encoding_bound_review.py
sat-search/experiments/sat_weight_slice_check.py
sat-search/experiments/slack_one_native_check.py
sat-search/experiments/slack_three_native_check.py
sat-search/experiments/slack_two_native_check.py
sat-search/experiments/sparse_rank_routing_check.py
sat-search/experiments/summarize_n5n8_benchmark.py
sat-search/experiments/summarize_percy_like_benchmark.py
sat-search/experiments/summarize_signed_solver_option_ablation.py
sat-search/experiments/summarize_synthesis.py
sat-search/experiments/synthesis_bench_check.py
sat-search/experiments/synthesis_followup_check.py
sat-search/experiments/tight_residual_check.py
sat-search/experiments/twocolor_completion_check.py
sat-search/experiments/verify_hard_cube_depth_sweep.py
sat-search/experiments/verify_hard_cube_worker_sweep.py
```

### One-off search, benchmark, and research prototypes

These are not classified as maintained simply because they generate a result or have a bounded
runner. The target-specific L-meta/PEqualNP group is called out separately for easier discovery.

```text
sat-search/experiments/audit_skipped_budget_certificates.py
sat-search/experiments/bnb_depth_probe.py
sat-search/experiments/cache_key_probe.py
sat-search/experiments/cert_bench7.py
sat-search/experiments/certify_module_minima.py
sat-search/experiments/certify_skipped_budget_drups.py
sat-search/experiments/certify_split.py
sat-search/experiments/conditional_counter_ablation.py
sat-search/experiments/conditional_singleton_header.py
sat-search/experiments/cube_depth_sweep.py
sat-search/experiments/cube_worker_sweep.py
sat-search/experiments/excess3_ladder.py
sat-search/experiments/excess3_not_confirm.py
sat-search/experiments/external_upper_bench.py
sat-search/experiments/fanout_ab.py
sat-search/experiments/fastkey_e5.py
sat-search/experiments/first_gate_compare.py
sat-search/experiments/frontend_transfer_screen.py
sat-search/experiments/l1343_accept.py
sat-search/experiments/l1343_acceptb.py
sat-search/experiments/l1343_bnb.py
sat-search/experiments/l1343_case_b_other_solvers.py
sat-search/experiments/l1343_case_b_portcert_probe.py
sat-search/experiments/l1343_diag.py
sat-search/experiments/l1343_fasttest.py
sat-search/experiments/l1343_quicktest.py
sat-search/experiments/l612_counts.py
sat-search/experiments/mixed_rank_cuts_bench.py
sat-search/experiments/mixed_rank_cuts_native.py
sat-search/experiments/module_core_minima.py
sat-search/experiments/module_corpus.py
sat-search/experiments/module_fpt_bench.py
sat-search/experiments/multi_component_bound_bench.py
sat-search/experiments/native_build_compare.py
sat-search/experiments/native_kernel_timing.py
sat-search/experiments/native_profile.py
sat-search/experiments/native_upper_bench.py
sat-search/experiments/one_fork_cofactor_bound.py
sat-search/experiments/partial_not_bound.py
sat-search/experiments/phase_first_production.py
sat-search/experiments/port_certificate_construction.py
sat-search/experiments/prefix_restriction_probe.py
sat-search/experiments/ps_block_threshold.py
sat-search/experiments/quotient_order_bench.py
sat-search/experiments/reader_caps_ssv.py
sat-search/experiments/recursive_constructive_solver_ablation.py
sat-search/experiments/restriction_burst_sweep.py
sat-search/experiments/restriction_capture.py
sat-search/experiments/restriction_counter_summary.py
sat-search/experiments/round1_ab.py
sat-search/experiments/sat_gadget_exact.py
sat-search/experiments/search_l_meta_523.py
sat-search/experiments/second_chance_encoding.py
sat-search/experiments/shared_cofactor_decoder.py
sat-search/experiments/sharing_ladder_corpus.py
sat-search/experiments/signed_solver_option_ablation.py
sat-search/experiments/skeleton_not_bench.py
sat-search/experiments/win_deadline_run.py
sat-search/experiments/pcx109/probe.py
sat-search/experiments/pcx109/rand.py
```

PEqualNP or problem-ID-specific scripts include `sat-search/experiments/search_l_meta_523.py`,
`sat-search/experiments/sat_gadget_exact.py`, `sat-search/experiments/pequalnp_fanout_check.py`,
`sat-search/experiments/pequalnp_graph_check.py`, the `l1343_*.py` family, and the L18065
corpus tools. Their targets and evidence live in the matching problem/topic notes and result
records; the filenames alone do not imply a current open task.

### Superseded/archive material

- `sat-search/experiments/archive/l1343_size19_partialordered.py` — its own header calls it an
  archived L-meta-1343 shard-2 size-19 evidence driver. Preserve as historical evidence; do not
  treat it as the active shard runner.

## Promotion and archive decisions

Record a future promotion only after identifying an owner, stable interface, caller migration,
independent coverage, and evidence grade. Put reusable algorithms and their regression checks in
the maintained `sat-search/theory/`, `sat-search/verify/`, or solver component with topic-note
links; update the result manifests and this inventory when paths change. Keep research claims,
negative results, and exact commands in topic notes/results. Record any later archive move and
old-to-new path map in `archive/README.md` and update callers before moving a referenced script.
This snapshot does not approve any promotion or archival move.

## Audit method and limits

The file set came from `git ls-files sat-search/experiments`; AST import edges were checked
against repository Python sources, excluding generated build trees, vendored `external/`,
`.scratch-sat`, and bytecode caches. The counts above were checked against that tracked list and
the categories are disjoint. Filename conventions and docstrings drive the check/prototype split.
Static scanning can miss shell-launched scripts, dynamic imports, and runtime `sys.path` effects;
the selected caller edges above are evidence examples, not a promise that every indirect caller is
listed. Result manifests and topic notes are cited where inspected; this inventory does not claim
that every script has a manifest or an active topic record.

#pragma once

#include "synsat.hpp"

#include <cstdint>
#include <cstddef>
#include <functional>
#include <memory>
#include <string>
#include <vector>

namespace synsat {

struct CubeLrupCertificate;

enum class AigStatus { Sat, Unsat, Unknown };
enum class CegarRowPolicy {
  SeededRandom = 0,
  FirstCounterexample = 1,
  Diverse = 2,
  InformationGain = 3
};
enum class CegarRefinement { Single = 0, Batch = 1, AllFailing = 2, Adaptive = 3 };
enum class SearchProfile { Standard = 0, Light = 1, Adaptive = 2 };
enum class ExactlyOnePolicy { Sequential = 0, Pairwise = 1, Hybrid = 2, Native = 3 };
enum class OperatorOrderPolicy { Native = 0, PercyAig = 1 };
enum class ClauseInsertionOrder {
  Original = 0,
  ShortFirst = 1,
  LongFirst = 2,
  Lexicographic = 3
};

struct AigGate {
  int truth_table = 0;
  int fanin0 = -1;
  int fanin1 = -1;
};

struct AigOptions {
  // SSV row refinement: begin with a small subset, then add counterexamples.
  bool cegar = true;
  int initial_rows = 4;
  std::uint64_t seed = 0;
  // Per-budget seed portfolio: N > 1 runs N copies of each budget's search
  // with different CEGAR row seeds in parallel; the first SAT/UNSAT wins.
  int portfolio_workers = 1;
  // Rotate CDCL restarts by worker; worker 0 keeps the caller’s policy.
  bool diversify_portfolio_restarts = false;
  // Per-budget cube split: N >= 1 solves one cube per fanin-pair combination
  // of the last cube_depth gates on N threads; UNSAT needs every cube UNSAT,
  // any SAT cube is a witness. 0 = off. -1 (default, auto) enables the split
  // for standard CEGAR without topology fence, trace, LRUP or multi-worker
  // portfolio: 6 threads, or 16 for n=4 at budgets >=8. The default cube depth
  // remains 2.
  int cube_workers = -1;
  int cube_depth = 2;  // split on the fanin pairs of the last cube_depth gates
  bool cube_reuse = true;  // with CEGAR, one encoding per thread across its cubes
  CegarRowPolicy cegar_row_policy = CegarRowPolicy::SeededRandom;
  CegarRefinement cegar_refinement = CegarRefinement::Single;
  int cegar_batch_size = 4;
  // Optional explicit row order. The listed cared rows are inserted in this
  // order before heuristic counterexample selection continues.
  std::vector<int> cegar_replay_rows;
  // Allocate all cared-row simulation variables before the first SAT call;
  // unactivated row variables stay out of the decision heap until used.
  bool preallocate_simulation_variables = true;
  // Reuse valid target rows discovered at smaller budgets as seeds at larger
  // budgets. This changes only the initial abstraction, never the solution set.
  bool reuse_cegar_rows_across_budgets = false;
  ExactlyOnePolicy exactly_one = ExactlyOnePolicy::Sequential;
  int pairwise_threshold = 8;

  // These are minimum-search constraints. The public API searches increasing
  // budgets from a caller-supplied proved lower bound; it is not an exact-size
  // arbitrary-prefix synthesis API.
  bool all_steps_used = true;
  bool colex_fanins = true;
  bool operator_order = true;
  OperatorOrderPolicy operator_order_policy = OperatorOrderPolicy::Native;
  bool basic_no_reapplication = true;
  bool basic_and_absorption = true;
  bool basic_or_absorption = true;
  bool full_no_reapplication = false;
  // Minimum-search-only phase-aware reconvergence rewrites. Disabled by default.
  bool signed_reconvergence_no_reapplication = false;
  // Symmetric-input order (Percy's symvar): when swapping inputs i < j leaves
  // the specification unchanged, the first gate reading i comes no later than
  // the first gate reading j. Proved compatible with the default breaks above
  // (colex, operator order, all-steps-used, basic no-reapplication); see
  // AUDIT_20261129.md. Its combination with other opt-in pruning is unproved.
  // 1 = on, 0 = off, -1 (default, auto) = on unless an opt-in pruning rule
  // outside that proof is enabled (see symvar_proved_compatible in synthesis.cpp).
  int symmetric_input_order = -1;
  // Signed-symmetry order: the symvar argument applied to every specification
  // symmetry tau(x)_i = x_{map[i]} xor s_i (input permutations with optional
  // input negations; n > 6 searches unsigned permutations only). Same proof
  // scope as symvar. 1 = on, 0 = off (default while unmeasured), -1 = auto.
  int signed_symmetry_order = 0;
  int symmetry_limit = 64;  // at most this many symmetries, smallest support first

  // Reorders clauses only within a formula-construction batch. The emitted
  // CNF and proof input use the same order as the solver.
  ClauseInsertionOrder clause_insertion_order = ClauseInsertionOrder::Original;
  bool trace_cegar_cnf = false;

  InitialVariableOrder initial_variable_order = InitialVariableOrder::Creation;
  InitialPolarity initial_polarity = InitialPolarity::Positive;

  bool produce_proof = false;
  bool lrup_proof = false;  // Requires produce_proof.
  bool retain_cube_lrup = false;  // Keep the checked package for export.
  bool proof_timing = false;  // Measure hot proof-recording code.
  bool verify_worker_proofs = false;  // Check an UNSAT claim before accepting it from a worker.
  // Optional textual mathematical certificate. Minimum search checks it
  // against the target before relying on its floor.
  std::string math_certificate;
  bool synthesis_branching = false;
  bool clause_subsumption = false;
  bool binary_implication_simplification = false;
  ReducePolicy reduce_policy = ReducePolicy::Lbd;
  std::uint64_t reduce_interval = 2000;
  // Learned-clause reduce schedule: +300 per reduce (0 = geometric x1.5); see
  // Solver::set_reduce_increment and AUDIT_20261129.md for the measurements.
  std::uint64_t reduce_increment = 300;
  RestartPolicy restart_policy = RestartPolicy::Geometric;
  // Standard watched-literal blocker cache; off until matched measurements
  // establish a benefit on the exact-synthesis workload.
  bool blocking_literals = false;
  bool clause_minimization = true;
  // Encode operators by their three nonzero-row truth-table positions.
  bool truth_table_operators = false;
  // Monotone basis: AND and OR gates only, no free input or output negation
  // (the pequalnp desk's Monotone2 / RepSizeAtMost model for non-constant
  // functions; copies and constant gates never shrink a minimum circuit).
  // The cared function must extend to a monotone function.
  bool monotone = false;
  // Factor selector-controlled fanin muxes from shared gate-operator semantics.
  bool factored_mux = false;
  // Target-derived sound restrictions on the final gate and PI fanout.
  bool prune_output_canalization = false;
  bool first_gate_bounds = false;
  bool cofactor_reader_caps = false;
  // Use recursive restriction-complexity lower bounds in the cofactor reader
  // frontier inequality. This is stronger than support-only reader caps.
  bool residual_frontier = false;
  // Exhaustive small-function lookup and recursive gate-elimination bounds.
  bool complexity_bounds = false;
  // Generalize elimination to every cared opposite-output pair (up to six
  // remaining inputs). Also strengthens requested reader caps.
  bool fanout_elimination_bound = false;
  // Historical >=4-input solver verdicts are NOT proof checked. Explicit opt-in.
  bool trust_archived_bounds = false;
  // Encode constant propagation under tight cofactors, and sole-reader rules.
  bool recursive_gate_elimination = false;
  int elimination_max_slack = 2;
  bool single_reader_constraints = false;
  int max_reader_subset_size = 1;
  bool essential_input_coverage = false;
  bool signed_path_constraints = false;
  // Reuse the sequential fanin selector prefixes to encode colex order.
  bool prefix_colex = false;
  // Independent topology fences can be solved by a small worker pool.
  int topology_workers = 1;
  // Skip fences violating higher-level fanin-slot capacity.
  bool filter_impossible_fences = false;
  // Optional witness-only pre-search, capped by candidate count.
  bool constructive = false;
  bool recursive_constructive = false;
  std::uint64_t constructive_attempts = 50000;
  int constructive_extra_gates = 2;
  std::string witness_cache;
  SearchProfile search_profile = SearchProfile::Standard;
  std::uint64_t light_conflicts = 10000;
  // Internal per-budget cumulative limit across incremental SAT calls.
  std::uint64_t conflict_budget = 0;
};

struct AigBudgetResult {
  AigStatus status = AigStatus::Unknown;
  int budget = -1;
  int rows_added = 0;
  int rows_reused = 0;
  int variables = 0;
  int clauses = 0;
  int first_gate_choices_excluded = 0;
  double first_gate_bounds_seconds = 0.0;
  Stats stats;
  std::vector<AigGate> gates;
  int output_node = -1;
  bool output_inverted = false;
  std::vector<std::vector<int>> cnf;
  int cegar_base_clause_count = 0;
  int cegar_base_variables = 0;
  // Cared assignment rows included in this budget's formula, in insertion order.
  std::vector<int> cegar_rows;
  // After each CEGAR row insertion, these give the cumulative clause count
  // and variable count, allowing exact round CNFs to be reconstructed.
  std::vector<std::size_t> cegar_clause_offsets;
  std::vector<int> cegar_round_variables;
  bool native_cardinality_used = false;
  // Rows generated from full-table candidate mismatches; these are the safe
  // selective candidates carried to a larger gate budget.
  std::vector<int> counterexample_rows;
  std::string drup;
  std::string lrup;
  int worker_certificates_checked = 0;
  double proof_check_seconds = -1.0;  // Set when a worker checked the returned artifact.
  double worker_check_sum_seconds = 0.0;  // Sum of elapsed check times across workers.
  double worker_check_max_seconds = 0.0;  // Largest per-worker sum.
  double cube_coverage_check_seconds = 0.0;
  double cube_assembly_seconds = 0.0;
  double proof_format_seconds = 0.0;
  std::size_t covered_cubes = 0;
  std::shared_ptr<const CubeLrupCertificate> cube_lrup;
  bool light_attempted = false;
  bool light_fallback = false;
  double light_seconds = 0.0;
  std::uint64_t light_conflicts = 0;
  std::string method = "sat";
  // Non-empty when this record came from one member of a topology-fence family.
  std::vector<int> topology_fence;
};

struct AigBudgetSummary {
  AigStatus status = AigStatus::Unknown;
  int budget = -1;
  int rows_added = 0;
  int rows_reused = 0;
  int variables = 0;
  int clauses = 0;
  double seconds = 0.0;
  Stats stats;
  int topology_fences_attempted = 0;
  int topology_workers_used = 0;
};

struct AigMinimumResult {
  AigStatus status = AigStatus::Unknown;
  int steps = -1;
  bool output_is_constant = false;
  int constant_value = 0;
  int output_node = -1;
  bool output_inverted = false;
  std::vector<AigGate> gates;
  std::vector<AigBudgetSummary> budgets;
  int mathematical_lower_bound = 0;
  int certified_math_lower_bound = 0;
  bool archived_bounds_enabled = false;
  std::uint64_t constructive_attempts = 0;
  double constructive_seconds = 0.0;
  int constructive_upper_bound = -1;
  std::string constructive_method;
  std::string witness_method = "sat";
  std::vector<int> topology_fence;
};

using AigBudgetCallback = std::function<void(const AigBudgetResult&, double)>;

// Truth and care are row-indexed vectors of length 2^n. Assignment row t sets
// input i to bit i of t. Care entries of zero are unconstrained.
AigBudgetResult solve_aig_minimum_budget(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int budget,
    const AigOptions& options = {});

// Search increasing gate budgets from start, which must be a sound lower bound
// for nontrivial functions. Constants and literals are detected directly at
// budget zero. Minimum-search constraints are enabled only in this interface.
AigMinimumResult minimum_aig(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int start, int max_budget,
    const AigOptions& options = {},
    const AigBudgetCallback& on_budget = {});

// Minimum search decomposed into exhaustive single-output topology fences.
// Each fence fixes gate counts by depth; all fences for every tested budget
// are explored, so this is complete for the same minimum AIG problem.
AigMinimumResult minimum_aig_topology_fences(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int start, int max_budget,
    const AigOptions& options = {},
    const AigBudgetCallback& on_fence = {});

std::vector<std::uint8_t> evaluate_aig(
    int n, const std::vector<AigGate>& gates, int output_node,
    bool output_inverted);

bool satisfies_aig(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, const std::vector<AigGate>& gates,
    int output_node, bool output_inverted);

const char* aig_status_name(AigStatus status);

} // namespace synsat

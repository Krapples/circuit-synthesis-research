#pragma once

#include "lrup_proof.hpp"

#include <atomic>
#include <cstdint>
#include <iosfwd>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace synsat {

enum class Result : int { Unknown = 0, Sat = 10, Unsat = 20 };
enum class ReducePolicy : int { Lbd = 0, Size = 1, Scope = 2, TieredLbd = 3 };
enum class RestartPolicy : int { Geometric = 0, Luby = 1, DynamicLbd = 2 };
enum class InitialVariableOrder : int {
  Creation = 0,
  ReverseCreation = 1,
  RolePriority = 2
};
enum class InitialPolarity : int { Positive = 0, Negative = 1 };

// Variable roles are optional hints supplied by the exact-synthesis encoder.
// Unknown variables remain ordinary SAT variables and are solved correctly.
enum class VarRole : int {
  Unknown = 0,
  GateOperation = 1,
  FaninSelector = 2,
  TruthValue = 3,
  GateArgument = 4,
  ReadOrUse = 5,
  Auxiliary = 6
};

struct VariableScope {
  VarRole role = VarRole::Unknown;
  int gate = -1;
  int row = -1;
};

struct DrupStep {
  std::vector<int> literals;
  bool deletion = false;
};

struct Stats {
  std::uint64_t conflicts = 0;
  std::uint64_t decisions = 0;
  std::uint64_t propagations = 0;
  std::uint64_t restarts = 0;
  std::uint64_t learned = 0;
  std::uint64_t deleted = 0;
  std::uint64_t reason_uses = 0;
  std::uint64_t watcher_blocker_hits = 0;
  std::uint64_t watcher_visits = 0;
  std::uint64_t watcher_clause_fetches = 0;
  std::uint64_t watcher_stale_entries = 0;
  std::uint64_t watcher_relocations = 0;
  std::uint64_t binary_visits = 0;
  std::uint64_t binary_propagations = 0;
  std::uint64_t binary_conflicts = 0;
  std::uint64_t learned_literals_before_minimization = 0;
  std::uint64_t learned_literals_removed = 0;
  std::uint64_t garbage_collections = 0;
  std::uint64_t clauses_relocated = 0;
  std::uint64_t watcher_clause_remaps = 0;
  std::uint64_t binary_clause_remaps = 0;
  std::uint64_t native_cardinality_propagations = 0;
  std::uint64_t native_cardinality_conflicts = 0;
  std::uint64_t long_clause_literal_scans = 0;
  std::uint64_t learned_lbd_updates = 0;
  std::uint64_t subsumed_clauses = 0;
  std::uint64_t binary_clauses_simplified = 0;
  std::uint64_t search_ns = 0;
  std::uint64_t proof_record_ns = 0;
};

class Solver {
public:
  Solver();
  ~Solver();

  bool add_clause(const std::vector<int>& clause);
  // Adds an at-most-one constraint over positive variable IDs. This native
  // form is intended for non-proof runs; proof runs should use its pairwise
  // CNF expansion so exported DRUP has an explicit input formula.
  void add_native_at_most_one(const std::vector<int>& variables);
  void set_variable_scope(int variable, VariableScope scope);
  void set_reduce_policy(ReducePolicy policy);
  void set_reduce_interval(std::uint64_t learned_clause_interval);
  // 0 (default): each reduce interval is 1.5x the previous one.
  // N > 0: arithmetic growth by N per reduce (Glucose-style), so the live
  // learned database grows like sqrt(conflicts) instead of linearly.
  void set_reduce_increment(std::uint64_t learned_clause_increment);
  void set_restart_policy(RestartPolicy policy);
  void set_synthesis_branching(bool enabled);
  void set_clause_subsumption(bool enabled);
  void set_binary_implication_simplification(bool enabled);
  void set_blocking_literals(bool enabled);
  void set_clause_minimization(bool enabled);
  void set_proof_enabled(bool enabled);
  void set_proof_timing(bool enabled);
  // Enable before adding clauses. An assumption refutation concludes with the
  // clause excluding that assumption tuple, or the empty clause at the root.
  void enable_lrup();
  void write_lrup(std::ostream& output) const;
  void set_initial_variable_order(InitialVariableOrder order);
  void set_initial_polarity(InitialPolarity polarity);
  void set_variable_active(int variable, bool active);
  void set_limits(std::uint64_t conflict_limit, std::uint64_t propagation_limit);

  // With proofs on, an UNSAT answer under assumptions logs the clause
  // (-a1 v ... v -ak) over the given assumptions; it is RUP from the clauses
  // and the logged lemmas, so cube refutations compose into one DRUP proof.
  Result solve(const std::vector<int>& assumptions = {});
  void interrupt();
  void clear_interrupt();

  int variable_count() const;
  int clause_count() const;
  const std::vector<int>& model() const;
  const std::vector<int>& assumption_core() const;
  Stats stats() const;
  std::string drup_proof() const;
  // Every logged lemma (learned clauses and assumption lemmas), whatever the
  // last result; an empty clause appears once the clauses are refuted.
  std::string drup_lemmas() const;
  // Consume the proof of a retired solver without converting it to text.
  std::vector<DrupStep> take_drup_steps() &&;
  std::vector<LrupStep> take_lrup_steps() &&;

private:
  Result solve_internal(const std::vector<int>& assumptions);
  struct Clause;
  struct ClauseStructuralMetadata;
  struct HeapEntry {
    int variable = -1;
  };
  struct Watcher {
    int clause = -1;
    int blocker = 0;
  };
  struct BinaryImplication {
    int implied = 0;
    int reason = -1;
  };
  enum class ClauseTier : std::uint8_t { Core = 0, Active = 1, Disposable = 2 };

  int decision_level() const;
  int literal_value(int literal) const;
  // Unchecked value lookup for literals already known to be in range.
  int fast_value(int literal) const;
  void rebuild_heap();
  void update_learned_lbd(int clause);
  bool literal_redundant(int variable, std::uint32_t abstract_levels);
  int literal_index(int literal) const;
  bool enqueue(int literal, int reason_clause);
  int propagate();
  void new_decision_level();
  void cancel_until(int level);
  int pick_branch_variable();
  void bump_variable(int variable);
  void decay_activities();
  void analyze(int conflict_clause, std::vector<int>& learned_clause,
               int& backtrack_level, int& lbd);
  void minimize_learned_clause(std::vector<int>& learned_clause);
  void recompute_learned_quality(std::vector<int>& learned_clause,
                                 int& backtrack_level, int& lbd);
  using ProofRef = LrupReference;
  ProofRef record_lrup(const std::vector<int>& lemma, const std::vector<int>& falsified,
                       ProofRef conflict, bool learned = false);
  void record_lrup_conflict(int clause, const std::vector<int>& assumptions = {});
  void record_lrup_deletion(int clause);
  int attach_clause(const std::vector<int>& literals, bool learned, int lbd,
                    bool attach_watches = true, ProofRef proof_ref = 0);
  int native_at_most_one_reason(int first_variable, int second_variable);
  void reduce_database();
  void garbage_collect();
  void maybe_garbage_collect();
  void rebuild_clause_occurrences();
  bool subsumed_by_existing(const std::vector<int>& literals) const;
  void simplify_binary_implications();
  void record_learned_lbd(int lbd);
  void note_clause_use(int clause);
  int clause_size(int clause) const;
  int clause_literal(int clause, std::size_t position) const;
  int& clause_literal(int clause, std::size_t position);
  std::vector<int> copy_clause_literals(int clause) const;
  void ensure_variable(int variable);
  void compute_clause_metadata(int clause);
  void collect_assumption_core_from_clause(int clause);
  void collect_assumption_core_from_variable(int variable,
                                             std::vector<std::uint8_t>& seen);
  void add_heap_entry(int variable);
  void remove_heap_entry(int variable);
  void sift_heap_up(std::size_t position);
  void sift_heap_down(std::size_t position);
  bool heap_higher_priority(int left, int right) const;
  double branching_score(int variable) const;
  static std::string format_clause(const std::vector<int>& clause);

  int variable_count_ = 0;
  ProofRef input_clause_count_ = 0;
  int active_clause_count_ = 0;
  bool consistent_ = true;
  bool proof_enabled_ = false;
  bool proof_timing_ = false;
  bool lrup_enabled_ = false;
  bool last_call_unsat_ = false;
  ReducePolicy reduce_policy_ = ReducePolicy::Lbd;
  RestartPolicy restart_policy_ = RestartPolicy::Geometric;
  bool blocking_literals_ = false;
  bool clause_minimization_ = true;
  bool synthesis_branching_ = false;
  bool clause_subsumption_ = false;
  bool binary_implication_simplification_ = false;
  bool binary_implication_simplification_pending_ = false;
  InitialVariableOrder initial_variable_order_ = InitialVariableOrder::Creation;
  InitialPolarity initial_polarity_ = InitialPolarity::Positive;
  std::vector<std::uint8_t> variable_active_;
  std::vector<int> assumption_by_level_;
  std::vector<int> assumption_core_;
  std::uint64_t conflict_limit_ = 0;
  std::uint64_t propagation_limit_ = 0;
  std::atomic<bool> interrupted_{false};

  std::vector<Clause> clauses_;
  // Allocated only while scope-based retention is active; keeps infrequent
  // synthesis annotations out of the hot clause descriptors.
  std::vector<ClauseStructuralMetadata> structural_metadata_;
  std::vector<int> literal_arena_;
  std::vector<int> live_long_learned_;
  std::vector<int> minimize_membership_;
  std::vector<std::uint32_t> minimize_visit_;
  std::uint32_t minimize_epoch_ = 0;
  // Per-conflict scratch buffers, kept to avoid an allocation per conflict.
  std::vector<int> analyze_touched_;
  std::vector<int> learned_scratch_;
  std::vector<int> minimize_stack_;
  std::vector<int> minimize_visited_;
  std::vector<int> minimize_removed_;
  // Unit clauses learned above level 0 (under assumptions). They are lost on
  // the final backtrack, so the next solve re-asserts them at level 0.
  std::vector<std::pair<int, int>> pending_root_units_;
  // Cached synthesis-branching multiplier per variable (role-derived).
  std::vector<double> branch_multiplier_;
  bool scope_metadata_dirty_ = false;
  std::vector<std::vector<Watcher>> watches_;
  std::vector<std::vector<BinaryImplication>> binary_watches_;
  std::vector<std::vector<int>> native_at_most_one_occurrences_;
  std::vector<std::vector<int>> native_at_most_one_constraints_;
  std::unordered_map<std::uint64_t, int> native_reason_clauses_;
  std::vector<std::vector<int>> clause_occurrences_;
  std::vector<std::int8_t> assignments_;
  std::vector<int> levels_;
  std::vector<int> reasons_;
  std::vector<int> trail_;
  std::vector<int> trail_limits_;
  std::size_t queue_head_ = 0;
  std::vector<int> seen_;
  std::vector<std::uint32_t> level_seen_;
  std::vector<double> variable_activity_;
  std::vector<int> heap_position_;
  std::vector<std::int8_t> saved_phase_;
  std::vector<VariableScope> variable_scope_;
  std::vector<int> model_;
  std::vector<DrupStep> proof_steps_;
  std::uint64_t proof_extra_ = 0;  // logged lemmas that are not learned clauses
  std::uint64_t proof_deletions_ = 0;
  std::string format_proof() const;
  std::vector<LrupStep> lrup_steps_;
  std::vector<ProofRef> lrup_refs_;
  ProofRef lrup_additions_ = 0;
  std::vector<std::uint32_t> lrup_seen_;
  std::uint32_t lrup_stamp_ = 0;
  std::vector<int> lrup_stack_;
  std::vector<std::pair<int, int>> lrup_binary_reasons_;

  // The queue is defined out-of-line because HeapEntry is private.
  std::vector<HeapEntry> heap_storage_;
  Stats stats_;
  double variable_increment_ = 1.0;
  std::uint64_t learned_since_reduce_ = 0;
  std::uint64_t next_reduce_at_ = 2000;
  std::uint64_t reduce_increment_ = 0;
  std::uint64_t restart_interval_ = 100;
  std::uint64_t restart_index_ = 1;
  std::uint64_t conflicts_since_restart_ = 0;
  std::vector<int> recent_lbd_window_;
  std::size_t recent_lbd_next_ = 0;
  std::size_t recent_lbd_count_ = 0;
  std::uint64_t recent_lbd_sum_ = 0;
  double global_lbd_average_ = 0.0;
  std::uint64_t global_lbd_samples_ = 0;
  std::uint64_t dynamic_restart_min_conflicts_ = 50;
  std::uint64_t reduce_round_ = 0;
  std::uint32_t level_stamp_ = 0;
  int last_result_ = static_cast<int>(Result::Unknown);
};

} // namespace synsat

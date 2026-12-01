#include "synsat.hpp"

#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstdlib>
#include <limits>
#include <set>
#include <sstream>
#include <stdexcept>
#include <tuple>

namespace synsat {

// Field order packs the descriptor into 48 bytes (was 72), so a watcher visit
// that fetches the descriptor touches one cache line.
struct Solver::Clause {
  std::size_t offset = 0;
  double recent_activity = 0.0;
  std::array<int, 2> watch_literals{};
  std::uint32_t size = 0;
  std::uint32_t scan_position = 2;
  int lbd = 0;
  std::uint32_t reason_uses = 0; // saturating
  bool learned = false;
  bool deleted = false;
  // Unwatched binary reason synthesized by the native at-most-one propagator.
  // native_reason_clauses_ references it, so it must never be deleted.
  bool native_reason = false;
  ClauseTier tier = ClauseTier::Active;
};

struct Solver::ClauseStructuralMetadata {
  int gate_scope = 0;
  int row_scope = 0;
  int role_kinds = 0;
  std::array<int, 7> role_histogram{};
};

namespace {

// A solve timer excludes the time measured by its nested proof-record timers.
class ElapsedTimer {
public:
  explicit ElapsedTimer(std::uint64_t* total, const std::uint64_t* exclude = nullptr)
      : total_(total), exclude_(exclude), start_(total ? Clock::now() : Clock::time_point{}),
        initial_exclusion_(exclude ? *exclude : 0) {}

  ~ElapsedTimer() {
    if (!total_) return;
    const auto elapsed = std::chrono::duration_cast<std::chrono::nanoseconds>(
        Clock::now() - start_).count();
    const auto excluded = exclude_ ? *exclude_ - initial_exclusion_ : 0;
    const auto duration = static_cast<std::uint64_t>(elapsed);
    if (duration > excluded) *total_ += duration - excluded;
  }

private:
  using Clock = std::chrono::steady_clock;
  std::uint64_t* total_;
  const std::uint64_t* exclude_;
  Clock::time_point start_;
  std::uint64_t initial_exclusion_;
};
constexpr int kNoConflict = -1;
constexpr int kInterrupted = -2;

std::uint64_t luby_value(std::uint64_t index) {
  if (index == 0) throw std::invalid_argument("Luby sequence is one-indexed");
  while (true) {
    std::uint64_t size = 1;
    while (size <= index) {
      if (size > std::numeric_limits<std::uint64_t>::max() / 2) return 1;
      size <<= 1;
    }
    if (index == size - 1) return size >> 1;
    index = index - (size >> 1) + 1;
  }
}

bool is_true(int value) { return value > 0; }

// Watch lists use signed indexes 2 * (variable - 1) + sign.
constexpr int kMaxVariable = std::numeric_limits<int>::max() / 2 + 1;

int abs_literal(int literal) { return literal < 0 ? -literal : literal; }

bool normalize_clause(std::vector<int>& literals) {
  if (std::find(literals.begin(), literals.end(), std::numeric_limits<int>::min()) != literals.end())
    throw std::invalid_argument("literal magnitude exceeds the supported integer range");
  literals.erase(std::remove(literals.begin(), literals.end(), 0), literals.end());
  std::sort(literals.begin(), literals.end(), [](int left, int right) {
    const int left_var = abs_literal(left);
    const int right_var = abs_literal(right);
    return left_var != right_var ? left_var < right_var : left < right;
  });
  std::vector<int> normalized;
  normalized.reserve(literals.size());
  for (int literal : literals) {
    if (!normalized.empty() && normalized.back() == literal) continue;
    if (!normalized.empty() && normalized.back() == -literal) return false;
    normalized.push_back(literal);
  }
  literals.swap(normalized);
  return true;
}
} // namespace

Solver::Solver() = default;
Solver::~Solver() = default;

int Solver::clause_size(int clause) const {
  return static_cast<int>(clauses_[static_cast<std::size_t>(clause)].size);
}

int Solver::clause_literal(int clause, std::size_t position) const {
  const Clause& descriptor = clauses_[static_cast<std::size_t>(clause)];
  return literal_arena_[descriptor.offset + position];
}

int& Solver::clause_literal(int clause, std::size_t position) {
  const Clause& descriptor = clauses_[static_cast<std::size_t>(clause)];
  return literal_arena_[descriptor.offset + position];
}

std::vector<int> Solver::copy_clause_literals(int clause) const {
  const Clause& descriptor = clauses_[static_cast<std::size_t>(clause)];
  const auto begin = literal_arena_.begin() + static_cast<std::ptrdiff_t>(descriptor.offset);
  return std::vector<int>(begin, begin + static_cast<std::ptrdiff_t>(descriptor.size));
}

void Solver::ensure_variable(int variable) {
  if (variable <= variable_count_) return;
  if (variable > kMaxVariable)
    throw std::invalid_argument("variable exceeds the supported watch index range");
  const int old_count = variable_count_;
  variable_count_ = variable;
  assignments_.resize(variable_count_, 0);
  levels_.resize(variable_count_, 0);
  reasons_.resize(variable_count_, -1);
  seen_.resize(variable_count_, 0);
  minimize_membership_.resize(variable_count_, 0);
  minimize_visit_.resize(variable_count_, 0);
  level_seen_.resize(variable_count_ + 1, 0);
  variable_activity_.resize(variable_count_, 0.0);
  heap_position_.resize(variable_count_, -1);
  saved_phase_.resize(variable_count_, initial_polarity_ == InitialPolarity::Positive ? 1 : -1);
  variable_scope_.resize(variable_count_);
  branch_multiplier_.resize(variable_count_, 1.0);
  variable_active_.resize(variable_count_, 1);
  assumption_by_level_.resize(static_cast<std::size_t>(variable_count_) + 1, 0);
  watches_.resize(static_cast<std::size_t>(variable_count_) * 2);
  binary_watches_.resize(static_cast<std::size_t>(variable_count_) * 2);
  native_at_most_one_occurrences_.resize(static_cast<std::size_t>(variable_count_));
  if (clause_subsumption_)
    clause_occurrences_.resize(static_cast<std::size_t>(variable_count_) * 2);
  for (int v = old_count; v < variable_count_; ++v) add_heap_entry(v);
}

void Solver::add_heap_entry(int variable) {
  if (variable < 0 || variable >= variable_count_ || assignments_[variable] != 0) return;
  if (!variable_active_[static_cast<std::size_t>(variable)]) return;
  if (heap_position_[static_cast<std::size_t>(variable)] >= 0) return;
  heap_position_[static_cast<std::size_t>(variable)] = static_cast<int>(heap_storage_.size());
  heap_storage_.push_back({variable});
  sift_heap_up(heap_storage_.size() - 1);
}

bool Solver::heap_higher_priority(int left, int right) const {
  const double left_score = branching_score(left);
  const double right_score = branching_score(right);
  if (left_score != right_score) return left_score > right_score;
  if (initial_variable_order_ == InitialVariableOrder::ReverseCreation)
    return left > right;
  if (initial_variable_order_ == InitialVariableOrder::RolePriority) {
    const auto rank = [this](int variable) {
      switch (variable_scope_[static_cast<std::size_t>(variable)].role) {
        case VarRole::GateOperation: return 0;
        case VarRole::FaninSelector: return 1;
        case VarRole::TruthValue: return 2;
        case VarRole::GateArgument: return 3;
        case VarRole::ReadOrUse: return 4;
        case VarRole::Auxiliary: return 5;
        case VarRole::Unknown: return 6;
      }
      return 6;
    };
    const int left_rank = rank(left);
    const int right_rank = rank(right);
    if (left_rank != right_rank) return left_rank < right_rank;
  }
  return left < right;
}

namespace {
double role_multiplier(VarRole role) {
  switch (role) {
    case VarRole::GateOperation: return 1.10;
    case VarRole::FaninSelector: return 1.06;
    case VarRole::GateArgument: return 1.03;
    case VarRole::TruthValue: return 1.00;
    case VarRole::Unknown: return 1.00;
    case VarRole::ReadOrUse: return 0.94;
    case VarRole::Auxiliary: return 0.88;
  }
  return 1.00;
}
} // namespace

double Solver::branching_score(int variable) const {
  const double activity = variable_activity_[static_cast<std::size_t>(variable)];
  if (!synthesis_branching_) return activity;
  // Cached per variable: heap comparisons call this twice per step.
  const double multiplier = branch_multiplier_[static_cast<std::size_t>(variable)];
  // The small prior breaks the all-zero-activity tie toward structural
  // synthesis choices; the multiplicative term lets learned activity dominate.
  return activity * multiplier + 0.001 * multiplier;
}

void Solver::rebuild_heap() {
  for (std::size_t position = heap_storage_.size() / 2; position > 0; --position)
    sift_heap_down(position - 1);
}

void Solver::sift_heap_up(std::size_t position) {
  while (position > 0) {
    const std::size_t parent = (position - 1) / 2;
    if (!heap_higher_priority(heap_storage_[position].variable,
                              heap_storage_[parent].variable)) break;
    std::swap(heap_storage_[position], heap_storage_[parent]);
    heap_position_[static_cast<std::size_t>(heap_storage_[position].variable)] =
        static_cast<int>(position);
    heap_position_[static_cast<std::size_t>(heap_storage_[parent].variable)] =
        static_cast<int>(parent);
    position = parent;
  }
}

void Solver::sift_heap_down(std::size_t position) {
  while (true) {
    const std::size_t left = 2 * position + 1;
    const std::size_t right = left + 1;
    std::size_t best = position;
    if (left < heap_storage_.size() &&
        heap_higher_priority(heap_storage_[left].variable,
                             heap_storage_[best].variable)) best = left;
    if (right < heap_storage_.size() &&
        heap_higher_priority(heap_storage_[right].variable,
                             heap_storage_[best].variable)) best = right;
    if (best == position) break;
    std::swap(heap_storage_[position], heap_storage_[best]);
    heap_position_[static_cast<std::size_t>(heap_storage_[position].variable)] =
        static_cast<int>(position);
    heap_position_[static_cast<std::size_t>(heap_storage_[best].variable)] =
        static_cast<int>(best);
    position = best;
  }
}

void Solver::remove_heap_entry(int variable) {
  if (variable < 0 || static_cast<std::size_t>(variable) >= heap_position_.size()) return;
  const int stored = heap_position_[static_cast<std::size_t>(variable)];
  if (stored < 0) return;
  const std::size_t position = static_cast<std::size_t>(stored);
  const std::size_t last = heap_storage_.size() - 1;
  heap_position_[static_cast<std::size_t>(variable)] = -1;
  if (position == last) {
    heap_storage_.pop_back();
    return;
  }
  heap_storage_[position] = heap_storage_[last];
  heap_position_[static_cast<std::size_t>(heap_storage_[position].variable)] =
      static_cast<int>(position);
  heap_storage_.pop_back();
  if (position > 0 && heap_higher_priority(
          heap_storage_[position].variable,
          heap_storage_[(position - 1) / 2].variable)) sift_heap_up(position);
  else sift_heap_down(position);
}

int Solver::decision_level() const { return static_cast<int>(trail_limits_.size()); }

int Solver::literal_value(int literal) const {
  if (literal == 0) return 0;
  const int variable = abs_literal(literal) - 1;
  if (variable < 0 || variable >= variable_count_) return 0;
  const int value = assignments_[variable];
  return literal > 0 ? value : -value;
}

int Solver::fast_value(int literal) const {
  const int value = assignments_[static_cast<std::size_t>(abs_literal(literal) - 1)];
  return literal > 0 ? value : -value;
}

int Solver::literal_index(int literal) const {
  const int variable = abs_literal(literal) - 1;
  return 2 * variable + (literal < 0 ? 1 : 0);
}

bool Solver::enqueue(int literal, int reason_clause) {
  const int value = fast_value(literal);
  if (value > 0) return true;
  if (value < 0) return false;
  const int variable = abs_literal(literal) - 1;
  // The heap is lazy: assigned variables stay in it and pick_branch_variable
  // discards them. Removing here cost O(log n) per propagated literal, and the
  // phase is saved on backtrack by cancel_until.
  assignments_[variable] = static_cast<std::int8_t>(literal > 0 ? 1 : -1);
  levels_[variable] = decision_level();
  reasons_[variable] = reason_clause;
  trail_.push_back(literal);
  if (reason_clause >= 0) ++stats_.propagations;
  return true;
}

int Solver::attach_clause(const std::vector<int>& literals, bool learned, int lbd,
                          bool attach_watches, ProofRef proof_ref) {
  Clause clause;
  clause.offset = literal_arena_.size();
  clause.size = static_cast<std::uint32_t>(literals.size());
  clause.learned = learned;
  clause.lbd = lbd;
  clause.tier = lbd <= 2 ? ClauseTier::Core : (lbd <= 6 ? ClauseTier::Active : ClauseTier::Disposable);
  if (clause.size >= 2) {
    clause.watch_literals = {literals[0], literals[1]};
  }

  const int id = static_cast<int>(clauses_.size());
  literal_arena_.insert(literal_arena_.end(), literals.begin(), literals.end());
  clauses_.push_back(std::move(clause));
  if (lrup_enabled_) lrup_refs_.push_back(proof_ref);
  if (reduce_policy_ == ReducePolicy::Scope) structural_metadata_.emplace_back();
  if (!learned) binary_implication_simplification_pending_ = true;
  if (reduce_policy_ == ReducePolicy::Scope) compute_clause_metadata(id);
  if (clause_subsumption_)
    for (std::size_t position = 0; position < literals.size(); ++position)
      clause_occurrences_[static_cast<std::size_t>(literal_index(literals[position]))].push_back(id);
  ++active_clause_count_;
  if (learned) {
    ++stats_.learned;
    if (clause_size(id) > 2) live_long_learned_.push_back(id);
    ++learned_since_reduce_;
    if (proof_enabled_) {
      const ElapsedTimer timing(proof_timing_ ? &stats_.proof_record_ns : nullptr);
      proof_steps_.push_back({copy_clause_literals(id), false});
    }
  }
  if (attach_watches && clause_size(id) == 2) {
    const int first = clause_literal(id, 0);
    const int second = clause_literal(id, 1);
    binary_watches_[literal_index(-first)].push_back({second, id});
    binary_watches_[literal_index(-second)].push_back({first, id});
  } else if (attach_watches && clause_size(id) >= 3) {
    const int first = clause_literal(id, 0);
    const int second = clause_literal(id, 1);
    watches_[literal_index(first)].push_back({id, second});
    watches_[literal_index(second)].push_back({id, first});
  }
  return id;
}

void Solver::compute_clause_metadata(int clause_id) {
  Clause& clause = clauses_.at(static_cast<std::size_t>(clause_id));
  if (structural_metadata_.size() < clauses_.size())
    structural_metadata_.resize(clauses_.size());
  ClauseStructuralMetadata& metadata = structural_metadata_.at(static_cast<std::size_t>(clause_id));
  std::set<int> gates;
  std::set<int> rows;
  std::array<bool, 7> roles{};
  metadata.role_histogram.fill(0);
  for (std::size_t i = 0; i < clause.size; ++i) {
    const int literal = clause_literal(clause_id, i);
    const int variable = abs_literal(literal) - 1;
    if (variable < 0 || variable >= variable_count_) continue;
    const VariableScope& scope = variable_scope_[variable];
    const int role = static_cast<int>(scope.role);
    if (role >= 0 && role < static_cast<int>(roles.size())) {
      roles[role] = true;
      ++metadata.role_histogram[static_cast<std::size_t>(role)];
    }
    if (scope.gate >= 0) gates.insert(scope.gate);
    if (scope.row >= 0) rows.insert(scope.row);
  }
  metadata.gate_scope = static_cast<int>(gates.size());
  metadata.row_scope = static_cast<int>(rows.size());
  metadata.role_kinds = static_cast<int>(std::count(roles.begin(), roles.end(), true));
}

void Solver::record_learned_lbd(int lbd) {
  if (restart_policy_ != RestartPolicy::DynamicLbd) return;
  if (recent_lbd_window_.empty()) recent_lbd_window_.assign(64, 0);
  if (global_lbd_samples_ == 0) global_lbd_average_ = static_cast<double>(lbd);
  else {
    const double alpha = global_lbd_samples_ < 128
        ? 1.0 / static_cast<double>(global_lbd_samples_ + 1)
        : 1.0 / 128.0;
    global_lbd_average_ += alpha * (static_cast<double>(lbd) - global_lbd_average_);
  }
  ++global_lbd_samples_;
  if (recent_lbd_count_ == recent_lbd_window_.size())
    recent_lbd_sum_ -= static_cast<std::uint64_t>(recent_lbd_window_[recent_lbd_next_]);
  else
    ++recent_lbd_count_;
  recent_lbd_window_[recent_lbd_next_] = lbd;
  recent_lbd_sum_ += static_cast<std::uint64_t>(lbd);
  recent_lbd_next_ = (recent_lbd_next_ + 1) % recent_lbd_window_.size();
}

// Called once per propagation. Learned clauses refresh their LBD here (the
// original rule, kept so search behavior is unchanged). Moving the refresh to
// conflict analysis (Glucose) was measured: cheaper per conflict but it moved
// more clauses into the Core tier and gave mixed conflict counts.
void Solver::note_clause_use(int clause_id) {
  if (clause_id < 0 || static_cast<std::size_t>(clause_id) >= clauses_.size()) return;
  Clause& clause = clauses_[static_cast<std::size_t>(clause_id)];
  if (clause.reason_uses != std::numeric_limits<std::uint32_t>::max()) ++clause.reason_uses;
  clause.recent_activity += 1.0;
  ++stats_.reason_uses;
  update_learned_lbd(clause_id);
}

void Solver::update_learned_lbd(int clause_id) {
  Clause& clause = clauses_[static_cast<std::size_t>(clause_id)];
  if (!clause.learned ||
      (reduce_policy_ != ReducePolicy::TieredLbd &&
       restart_policy_ != RestartPolicy::DynamicLbd)) return;
  if (++level_stamp_ == 0) {
    std::fill(level_seen_.begin(), level_seen_.end(), 0);
    level_stamp_ = 1;
  }
  int current_lbd = 0;
  const int* literals = literal_arena_.data() + clause.offset;
  for (std::uint32_t i = 0; i < clause.size; ++i) {
    const int variable = abs_literal(literals[i]) - 1;
    const int level = levels_[static_cast<std::size_t>(variable)];
    if (level <= 0) continue;
    if (static_cast<std::size_t>(level) >= level_seen_.size())
      level_seen_.resize(static_cast<std::size_t>(level) + 1, 0);
    if (level_seen_[static_cast<std::size_t>(level)] != level_stamp_) {
      level_seen_[static_cast<std::size_t>(level)] = level_stamp_;
      ++current_lbd;
    }
  }
  if (current_lbd == 0) current_lbd = 1;
  if (current_lbd < clause.lbd) {
    clause.lbd = current_lbd;
    ++stats_.learned_lbd_updates;
  }
  clause.tier = clause.lbd <= 2 ? ClauseTier::Core
                                : (clause.lbd <= 6 || clause.reason_uses >= 4
                                      ? ClauseTier::Active : ClauseTier::Disposable);
}

bool Solver::add_clause(const std::vector<int>& input) {
  ++input_clause_count_;
  if (!consistent_) return false;
  std::vector<int> literals = input;
  for (int literal : literals) {
    if (literal == std::numeric_limits<int>::min()) {
      throw std::invalid_argument("literal magnitude exceeds the supported integer range");
    }
    if (literal != 0) ensure_variable(abs_literal(literal));
  }
  if (!normalize_clause(literals)) return true; // tautology; variables still belong to the model
  ProofRef proof_ref = input_clause_count_;
  std::vector<int> root_false;

  // Calls after a solve occur at decision level zero. Simplifying against
  // permanent root assignments makes a newly added clause immediately
  // visible to watched propagation.
  if (decision_level() == 0) {
    std::vector<int> reduced;
    reduced.reserve(literals.size());
    bool satisfied = false;
    for (int literal : literals) {
      const int value = literal_value(literal);
      if (value > 0) {
        satisfied = true;
        break;
      }
      if (value == 0) reduced.push_back(literal);
      else if (lrup_enabled_) root_false.push_back(literal);
    }
    if (satisfied) return true;
    literals.swap(reduced);
  }

  if (literals.empty()) {
    if (lrup_enabled_) record_lrup(literals, root_false, proof_ref);
    consistent_ = false;
    return false;
  }
  if (clause_subsumption_ && subsumed_by_existing(literals)) {
    ++stats_.subsumed_clauses;
    return true;
  }
  if (!root_false.empty()) proof_ref = record_lrup(literals, root_false, proof_ref);
  const int id = attach_clause(literals, false, 0, true, proof_ref);
  if (clause_size(id) == 1 && !enqueue(clause_literal(id, 0), id)) {
    if (lrup_enabled_) record_lrup_conflict(id);
    consistent_ = false;
    return false;
  }
  return true;
}

void Solver::add_native_at_most_one(const std::vector<int>& input_variables) {
  if (proof_enabled_ || lrup_enabled_)
    throw std::logic_error("native cardinality requires explicit CNF clauses in proof mode");
  std::vector<int> variables = input_variables;
  for (int variable : variables) {
    if (variable <= 0) throw std::invalid_argument("cardinality variables must be positive IDs");
    ensure_variable(variable);
  }
  std::sort(variables.begin(), variables.end());
  variables.erase(std::unique(variables.begin(), variables.end()), variables.end());
  if (variables.size() <= 1) return;
  const int constraint = static_cast<int>(native_at_most_one_constraints_.size());
  native_at_most_one_constraints_.push_back(std::move(variables));
  for (int variable : native_at_most_one_constraints_.back())
    native_at_most_one_occurrences_[static_cast<std::size_t>(variable - 1)].push_back(constraint);
  // A constraint can be registered after root unit clauses. Replay the trail
  // once so their assignments also reach the native propagator.
  queue_head_ = 0;
}

int Solver::native_at_most_one_reason(int first_variable, int second_variable) {
  if (first_variable > second_variable) std::swap(first_variable, second_variable);
  const std::uint64_t key = (std::uint64_t(static_cast<std::uint32_t>(first_variable)) << 32) |
                            static_cast<std::uint32_t>(second_variable);
  const auto found = native_reason_clauses_.find(key);
  if (found != native_reason_clauses_.end()) return found->second;
  // A native reason restates an implication the propagator already enforces,
  // so it must not schedule another binary-implication simplification pass.
  const bool simplification_pending = binary_implication_simplification_pending_;
  const int reason = attach_clause({-first_variable, -second_variable}, false, 0, false);
  binary_implication_simplification_pending_ = simplification_pending;
  clauses_[static_cast<std::size_t>(reason)].native_reason = true;
  native_reason_clauses_.emplace(key, reason);
  return reason;
}

void Solver::set_variable_scope(int variable, VariableScope scope) {
  if (variable <= 0) return;
  ensure_variable(variable);
  const std::size_t index = static_cast<std::size_t>(variable - 1);
  variable_scope_[index] = scope;
  branch_multiplier_[index] = role_multiplier(scope.role);
  const int position = heap_position_[index];
  if (position >= 0) {
    sift_heap_up(static_cast<std::size_t>(position));
    sift_heap_down(static_cast<std::size_t>(heap_position_[index]));
  }
  // Recomputing every clause here made annotating V variables O(V * |F|);
  // solve() refreshes the metadata once instead.
  if (reduce_policy_ == ReducePolicy::Scope && !clauses_.empty()) scope_metadata_dirty_ = true;
}

void Solver::set_reduce_policy(ReducePolicy policy) {
  reduce_policy_ = policy;
  if (policy == ReducePolicy::Scope) {
    structural_metadata_.resize(clauses_.size());
    for (std::size_t id = 0; id < clauses_.size(); ++id)
      compute_clause_metadata(static_cast<int>(id));
  } else {
    structural_metadata_.clear();
  }
}
void Solver::set_reduce_interval(std::uint64_t learned_clause_interval) {
  next_reduce_at_ = std::max<std::uint64_t>(1, learned_clause_interval);
}
void Solver::set_reduce_increment(std::uint64_t learned_clause_increment) {
  reduce_increment_ = learned_clause_increment;
}
void Solver::set_restart_policy(RestartPolicy policy) {
  restart_policy_ = policy;
  restart_index_ = 1;
  restart_interval_ = 100;
  recent_lbd_window_.clear();
  recent_lbd_next_ = recent_lbd_count_ = recent_lbd_sum_ = 0;
  global_lbd_average_ = 0.0;
  global_lbd_samples_ = 0;
}
void Solver::set_synthesis_branching(bool enabled) {
  synthesis_branching_ = enabled;
  rebuild_heap();
}
void Solver::set_blocking_literals(bool enabled) { blocking_literals_ = enabled; }
void Solver::set_clause_minimization(bool enabled) { clause_minimization_ = enabled; }
void Solver::set_clause_subsumption(bool enabled) {
  if (clause_subsumption_ == enabled) return;
  clause_subsumption_ = enabled;
  if (enabled) rebuild_clause_occurrences();
  else clause_occurrences_.clear();
}
void Solver::set_binary_implication_simplification(bool enabled) {
  binary_implication_simplification_ = enabled;
  binary_implication_simplification_pending_ = enabled;
}
void Solver::set_proof_enabled(bool enabled) {
  if (enabled && lrup_enabled_) throw std::logic_error("choose DRUP or LRUP");
  // Refuse an incomplete log if proof recording starts after prior learning or
  // resumes after learning was omitted while recording was disabled.
  if (enabled && proof_steps_.size() != stats_.learned + proof_extra_ + proof_deletions_) {
    proof_enabled_ = false;
    return;
  }
  proof_enabled_ = enabled;
}

void Solver::set_proof_timing(bool enabled) { proof_timing_ = enabled; }

void Solver::enable_lrup() {
  if (input_clause_count_ != 0 || !clauses_.empty() || !native_at_most_one_constraints_.empty() ||
      proof_enabled_)
    throw std::logic_error("enable LRUP before adding clauses, without DRUP");
  lrup_enabled_ = true;
}

Solver::ProofRef Solver::record_lrup(const std::vector<int>& lemma,
                                    const std::vector<int>& falsified, ProofRef conflict,
                                    bool learned) {
  const ElapsedTimer timing(proof_timing_ ? &stats_.proof_record_ns : nullptr);
  lrup_seen_.resize(assignments_.size());
  if (++lrup_stamp_ == 0) {
    std::fill(lrup_seen_.begin(), lrup_seen_.end(), 0);
    ++lrup_stamp_;
  }
  // Negating the lemma fixes these variables to their current values. Walk
  // backwards from the conflict, then emit each other variable's reason
  // after its dependencies so the checker can propagate in the listed order.
  for (int literal : lemma) lrup_seen_[abs_literal(literal) - 1] = lrup_stamp_;
  LrupStep step;
  step.literals = lemma;
  if (learned) {
    // Binary minimization uses a potentially different reason than the trail.
    // Its other literal was still in the clause when the pivot was removed.
    // Reversing the removals therefore makes each binary hint unit.
    for (auto it = lrup_binary_reasons_.rbegin(); it != lrup_binary_reasons_.rend(); ++it) {
      lrup_seen_[abs_literal(it->first) - 1] = lrup_stamp_;
      step.hints.push_back(lrup_refs_[it->second]);
    }
  }
  for (int literal : falsified) lrup_stack_.push_back(abs_literal(literal));
  while (!lrup_stack_.empty()) {
    const int entry = lrup_stack_.back();
    lrup_stack_.pop_back();
    const int variable = abs_literal(entry) - 1;
    const int reason = reasons_[variable];
    if (entry < 0) {
      step.hints.push_back(lrup_refs_[reason]);
      continue;
    }
    if (lrup_seen_[variable] == lrup_stamp_) continue;
    lrup_seen_[variable] = lrup_stamp_;
    if (reason < 0) throw std::logic_error("LRUP trace reached an unexplained decision");
    lrup_stack_.push_back(-entry);
    for (int i = 0; i < clause_size(reason); ++i) {
      const int dependency = abs_literal(clause_literal(reason, i));
      if (dependency != entry) lrup_stack_.push_back(dependency);
    }
  }
  step.hints.push_back(conflict);
  lrup_steps_.push_back(std::move(step));
  return -++lrup_additions_;
}

void Solver::record_lrup_conflict(int clause, const std::vector<int>& assumptions) {
  std::vector<int> exclusion = assumptions;
  if (!normalize_clause(exclusion)) {
    const ElapsedTimer timing(proof_timing_ ? &stats_.proof_record_ns : nullptr);
    // The exclusion is tautological. Its negation contradicts itself
    // before any hint is needed.
    exclusion.clear();
    for (int literal : assumptions)
      if (literal != 0) exclusion.push_back(-literal);
    lrup_steps_.push_back({std::move(exclusion), {}, 0});
    ++lrup_additions_;
    return;
  }
  for (int& literal : exclusion) literal = -literal;
  if (clause < 0) throw std::logic_error("LRUP assumption conflict has no reason");
  auto core = assumptions.empty() ? std::vector<int>{} : assumption_core_;
  if (!normalize_clause(core)) throw std::logic_error("inconsistent LRUP assumption core");
  for (int& literal : core) literal = -literal;
  // A solve can stop before processing all assumptions. Prove the core
  // against the actual trail, then weaken it to the requested exclusion.
  const ProofRef proved = record_lrup(core, copy_clause_literals(clause), lrup_refs_[clause]);
  if (core.empty()) {
    consistent_ = false;
  } else if (exclusion != core) {
    const ElapsedTimer timing(proof_timing_ ? &stats_.proof_record_ns : nullptr);
    lrup_steps_.push_back({std::move(exclusion), {proved}, 0});
    ++lrup_additions_;
  }
}

void Solver::record_lrup_deletion(int clause) {
  const ElapsedTimer timing(proof_timing_ ? &stats_.proof_record_ns : nullptr);
  lrup_steps_.push_back({{}, {}, lrup_refs_[clause]});
}

void Solver::set_initial_variable_order(InitialVariableOrder order) {
  initial_variable_order_ = order;
  std::fill(heap_position_.begin(), heap_position_.end(), -1);
  heap_storage_.clear();
  for (int variable = 0; variable < variable_count_; ++variable)
    add_heap_entry(variable);
}

void Solver::set_initial_polarity(InitialPolarity polarity) {
  initial_polarity_ = polarity;
  const std::int8_t phase = polarity == InitialPolarity::Positive ? 1 : -1;
  std::fill(saved_phase_.begin(), saved_phase_.end(), phase);
}

void Solver::set_variable_active(int variable, bool active) {
  if (variable <= 0) throw std::invalid_argument("variable identifiers are one-based");
  ensure_variable(variable);
  const std::size_t index = static_cast<std::size_t>(variable - 1);
  variable_active_[index] = active ? 1 : 0;
  if (active) add_heap_entry(variable - 1);
  else remove_heap_entry(variable - 1);
}
void Solver::set_limits(std::uint64_t conflict_limit, std::uint64_t propagation_limit) {
  conflict_limit_ = conflict_limit;
  propagation_limit_ = propagation_limit;
}

int Solver::propagate() {
  std::uint64_t visited = 0;
  while (queue_head_ < trail_.size()) {
    if (interrupted_.load(std::memory_order_relaxed)) return kInterrupted;
    // Keep the propagation cursor on this assignment until its whole watch
    // list has been processed. If interruption arrives mid-list, the next
    // solve call must replay this assignment after the unread watchers have
    // been compacted back into the list.
    const int assigned = trail_[queue_head_];
    if (assigned > 0) {
      const int selected = assigned - 1;
      for (int constraint_id :
           native_at_most_one_occurrences_[static_cast<std::size_t>(selected)]) {
        const auto& variables = native_at_most_one_constraints_[
            static_cast<std::size_t>(constraint_id)];
        for (int other : variables) {
          if (other == assigned) continue;
          if (((visited++) & 4095U) == 0U && interrupted_.load(std::memory_order_relaxed))
            return kInterrupted;
          const int value = fast_value(-other);
          if (value > 0) continue;
          const int reason = native_at_most_one_reason(assigned, other);
          if (value < 0) {
            ++stats_.native_cardinality_conflicts;
            return reason;
          }
          if (!enqueue(-other, reason)) {
            ++stats_.native_cardinality_conflicts;
            return reason;
          }
          note_clause_use(reason);
          ++stats_.native_cardinality_propagations;
        }
      }
    }
    const int falsified = -assigned;
    std::vector<BinaryImplication>& implications = binary_watches_[literal_index(assigned)];
    for (const BinaryImplication& implication : implications) {
      if (((visited++) & 4095U) == 0U && interrupted_.load(std::memory_order_relaxed))
        return kInterrupted; // replaying this assignment is idempotent
      ++stats_.binary_visits;
      const int value = fast_value(implication.implied);
      if (value < 0) {
        ++stats_.binary_conflicts;
        return implication.reason;
      }
      if (value == 0) {
        if (!enqueue(implication.implied, implication.reason)) {
          ++stats_.binary_conflicts;
          return implication.reason;
        }
        note_clause_use(implication.reason);
        ++stats_.binary_propagations;
      }
    }
    std::vector<Watcher>& list = watches_[literal_index(falsified)];
    std::size_t read = 0;
    std::size_t write = 0;
    while (read < list.size()) {
      if (((visited++) & 4095U) == 0U && interrupted_.load(std::memory_order_relaxed)) {
        while (read < list.size()) list[write++] = list[read++];
        list.resize(write);
        return kInterrupted;
      }
      const Watcher watcher = list[read++];
      ++stats_.watcher_visits;
      const int clause_id = watcher.clause;
      // The blocker is a literal from this clause. If it is true, the clause
      // is satisfied regardless of which watch moved most recently, so avoid
      // loading the clause and inspecting its watched positions.
      if (blocking_literals_ && fast_value(watcher.blocker) > 0) {
        list[write++] = watcher;
        ++stats_.watcher_blocker_hits;
        continue;
      }
      ++stats_.watcher_clause_fetches;
      Clause& clause = clauses_[clause_id];
      if (clause.deleted || clause.size < 2) {
        ++stats_.watcher_stale_entries;
        continue;
      }

      int watched = -1;
      if (clause.watch_literals[0] == falsified) watched = 0;
      else if (clause.watch_literals[1] == falsified) watched = 1;
      if (watched < 0) {
        ++stats_.watcher_stale_entries;
        continue; // stale entry after a watch move
      }
      const int other_position = 1 - watched;
      const int other = clause.watch_literals[other_position];
      if (fast_value(other) > 0) {
        list[write++] = {clause_id, other};
        continue;
      }

      bool moved = false;
      const std::size_t body_size = clause.size - 2;
      std::size_t scan_start = clause.scan_position;
      if (scan_start < 2 || scan_start >= clause.size) scan_start = 2;
      for (std::size_t offset = 0; offset < body_size; ++offset) {
        const std::size_t k = 2 + ((scan_start - 2 + offset) % body_size);
        ++stats_.long_clause_literal_scans;
        if (fast_value(clause_literal(clause_id, k)) >= 0) {
          std::swap(clause_literal(clause_id, static_cast<std::size_t>(watched)),
                    clause_literal(clause_id, k));
          clause.watch_literals[watched] = clause_literal(clause_id, static_cast<std::size_t>(watched));
          clause.scan_position = static_cast<std::uint32_t>(k);
          watches_[literal_index(clause_literal(clause_id, static_cast<std::size_t>(watched)))].push_back({clause_id, other});
          ++stats_.watcher_relocations;
          moved = true;
          break;
        }
      }
      if (!moved)
        clause.scan_position = static_cast<std::uint32_t>(2 + ((scan_start - 1) % body_size));
      if (moved) continue;

      list[write++] = {clause_id, other};
      if (fast_value(other) < 0) {
        while (read < list.size()) list[write++] = list[read++];
        list.resize(write);
        return clause_id;
      }
      note_clause_use(clause_id);
      if (!enqueue(other, clause_id)) {
        while (read < list.size()) list[write++] = list[read++];
        list.resize(write);
        return clause_id;
      }
    }
    list.resize(write);
    ++queue_head_;
  }
  return kNoConflict;
}

void Solver::new_decision_level() { trail_limits_.push_back(static_cast<int>(trail_.size())); }

void Solver::cancel_until(int level) {
  if (decision_level() <= level) return;
  const std::size_t target = static_cast<std::size_t>(trail_limits_[level]);
  for (std::size_t i = trail_.size(); i > target; --i) {
    const int literal = trail_[i - 1];
    const int variable = abs_literal(literal) - 1;
    saved_phase_[variable] = assignments_[variable];
    assignments_[variable] = 0;
    levels_[variable] = 0;
    reasons_[variable] = -1;
    add_heap_entry(variable); // no-op when the lazy heap still holds it
  }
  trail_.resize(target);
  trail_limits_.resize(static_cast<std::size_t>(level));
  queue_head_ = std::min(queue_head_, trail_.size());
}

void Solver::bump_variable(int variable) {
  variable_activity_[variable] += variable_increment_;
  // With the lazy heap an assigned variable may still be stored; its key grew,
  // so it must be sifted too or the heap property breaks.
  const int position = heap_position_[static_cast<std::size_t>(variable)];
  if (position >= 0) sift_heap_up(static_cast<std::size_t>(position));
  if (variable_activity_[variable] > 1e100) {
    for (double& activity : variable_activity_) activity *= 1e-100;
    variable_increment_ *= 1e-100;
    // Synthesis branching scores are m * (a + 0.001). Uniform scaling of a
    // does not preserve the order between variables with different m once
    // the constant prior dominates, so the heap must be rebuilt.
    if (synthesis_branching_) rebuild_heap();
  }
}

void Solver::decay_activities() {
  variable_increment_ *= 1.0 / 0.95;
}

void Solver::analyze(int conflict_clause, std::vector<int>& learned_clause,
                     int& backtrack_level, int& lbd) {
  learned_clause.clear();
  if (lrup_enabled_) lrup_binary_reasons_.clear();
  learned_clause.push_back(0); // asserting literal is filled at the end
  int paths_at_current_level = 0;
  int pivot = 0;
  int trail_index = static_cast<int>(trail_.size()) - 1;
  int clause_id = conflict_clause;
  std::vector<int>& touched = analyze_touched_;
  touched.clear();
  const int current_level = decision_level();

  do {
    const Clause& clause = clauses_[static_cast<std::size_t>(clause_id)];
    const int* literals = literal_arena_.data() + clause.offset;
    const int pivot_variable_skip = pivot != 0 ? abs_literal(pivot) - 1 : -1;
    for (std::uint32_t i = 0; i < clause.size; ++i) {
      const int literal = literals[i];
      const int variable = abs_literal(literal) - 1;
      if (variable == pivot_variable_skip) continue;
      if (seen_[variable] || levels_[variable] == 0) continue;
      seen_[variable] = 1;
      touched.push_back(variable);
      bump_variable(variable);
      if (levels_[variable] == current_level) {
        ++paths_at_current_level;
      } else {
        learned_clause.push_back(literal);
      }
    }

    while (trail_index >= 0 && !seen_[abs_literal(trail_[trail_index]) - 1]) --trail_index;
    if (trail_index < 0) {
      for (int variable : touched) seen_[variable] = 0;
      throw std::logic_error("CDCL conflict analysis exhausted the trail");
    }
    pivot = trail_[trail_index--];
    const int pivot_variable = abs_literal(pivot) - 1;
    seen_[pivot_variable] = 0;
    --paths_at_current_level;
    clause_id = reasons_[pivot_variable];
    if (paths_at_current_level > 0 && clause_id < 0) {
      for (int variable : touched) seen_[variable] = 0;
      throw std::logic_error("multiple decision variables at one CDCL level");
    }
  } while (paths_at_current_level > 0);

  learned_clause[0] = -pivot;
  for (int variable : touched) seen_[variable] = 0;

  stats_.learned_literals_before_minimization += learned_clause.size();
  if (clause_minimization_) minimize_learned_clause(learned_clause);
  recompute_learned_quality(learned_clause, backtrack_level, lbd);
}

// Recursive minimization (Sorensson/Biere), iterative so deep implication
// chains cannot overflow the native stack. A literal is redundant when every
// antecedent in its reason is in the clause or recursively redundant.
//
// Soundness of the shared cache: reasons point strictly backwards on the
// trail, so the dependency graph is acyclic, and clause literals removed
// earlier may still count as present (MiniSat semantics). Hence "removable"
// and "failed" marks are valid for the whole conflict, not one candidate.
//
// Pruning: a non-member u can be redundant only if the level of u also occurs
// in the clause; otherwise its derivation needs that level's decision, which
// is absent. The 32-bit level abstraction tests this with no false negatives.
bool Solver::literal_redundant(int root, std::uint32_t abstract_levels) {
  const std::uint32_t failed = minimize_epoch_;
  const std::uint32_t removable = minimize_epoch_ + 1;
  minimize_stack_.clear();
  minimize_visited_.clear();
  minimize_stack_.push_back(root);
  while (!minimize_stack_.empty()) {
    const int variable = minimize_stack_.back();
    minimize_stack_.pop_back();
    const int reason = reasons_[static_cast<std::size_t>(variable)];
    const Clause& clause = clauses_[static_cast<std::size_t>(reason)];
    const int* literals = literal_arena_.data() + clause.offset;
    for (std::uint32_t i = 0; i < clause.size; ++i) {
      const int dependency = abs_literal(literals[i]) - 1;
      const std::size_t d = static_cast<std::size_t>(dependency);
      if (dependency == variable || levels_[d] == 0) continue;
      if (minimize_membership_[d]) continue;
      std::uint32_t& mark = minimize_visit_[d];
      if (mark == removable) continue;
      const int dependency_reason = reasons_[d];
      if (mark == failed || dependency_reason < 0 ||
          clauses_[static_cast<std::size_t>(dependency_reason)].deleted ||
          ((1U << (levels_[d] & 31)) & abstract_levels) == 0) {
        // Optimistic marks from this search are unproven: clear them and
        // keep only the definite failure.
        for (int visited : minimize_visited_)
          minimize_visit_[static_cast<std::size_t>(visited)] = 0;
        mark = failed;
        return false;
      }
      mark = removable; // optimistic; proven once the stack drains
      minimize_visited_.push_back(dependency);
      minimize_stack_.push_back(dependency);
    }
  }
  return true;
}

void Solver::minimize_learned_clause(std::vector<int>& learned_clause) {
  if (learned_clause.size() <= 1) return;
  if (minimize_epoch_ >= std::numeric_limits<std::uint32_t>::max() - 2) {
    std::fill(minimize_visit_.begin(), minimize_visit_.end(), 0);
    minimize_epoch_ = 0;
  }
  minimize_epoch_ += 2;
  std::uint32_t abstract_levels = 0;
  for (int lit : learned_clause) {
    const std::size_t variable = static_cast<std::size_t>(abs_literal(lit) - 1);
    minimize_membership_[variable] = lit;
    abstract_levels |= 1U << (levels_[variable] & 31);
  }
  minimize_removed_.clear();
  std::size_t write = 1;
  for (std::size_t i = 1; i < learned_clause.size(); ++i) {
    const int lit = learned_clause[i];
    const int variable = abs_literal(lit) - 1;
    const int reason = reasons_[static_cast<std::size_t>(variable)];
    if (reason >= 0 && !clauses_[static_cast<std::size_t>(reason)].deleted &&
        literal_redundant(variable, abstract_levels)) {
      minimize_removed_.push_back(variable);
      ++stats_.learned_literals_removed;
      continue;
    }
    learned_clause[write++] = lit;
  }
  learned_clause.resize(write);
  // The binary pass needs exact current membership.
  for (int variable : minimize_removed_)
    minimize_membership_[static_cast<std::size_t>(variable)] = 0;
  // Binary strengthening: (l v y v R) and (-l v y) resolve to (y v R).
  write = 1;
  for (std::size_t i = 1; i < learned_clause.size(); ++i) {
    const int lit = learned_clause[i];
    bool resolved = false;
    for (const auto& implication : binary_watches_[static_cast<std::size_t>(literal_index(lit))]) {
      if (minimize_membership_[static_cast<std::size_t>(abs_literal(implication.implied) - 1)] ==
          implication.implied) {
        if (lrup_enabled_) lrup_binary_reasons_.emplace_back(lit, implication.reason);
        resolved = true;
        break;
      }
    }
    if (resolved) {
      minimize_membership_[static_cast<std::size_t>(abs_literal(lit) - 1)] = 0;
      ++stats_.learned_literals_removed;
    } else {
      learned_clause[write++] = lit;
    }
  }
  learned_clause.resize(write);
  for (int lit : learned_clause)
    minimize_membership_[static_cast<std::size_t>(abs_literal(lit) - 1)] = 0;
}

void Solver::recompute_learned_quality(std::vector<int>& learned_clause,
                                       int& backtrack_level, int& lbd) {
  backtrack_level = 0;
  if (learned_clause.size() > 1) {
    std::size_t best = 1;
    for (std::size_t i = 1; i < learned_clause.size(); ++i) {
      const int level = levels_[abs_literal(learned_clause[i]) - 1];
      if (level > backtrack_level) {
        backtrack_level = level;
        best = i;
      }
    }
    std::swap(learned_clause[1], learned_clause[best]);
  }

  if (++level_stamp_ == 0) {
    std::fill(level_seen_.begin(), level_seen_.end(), 0);
    level_stamp_ = 1;
  }
  lbd = 0;
  for (int literal : learned_clause) {
    const int level = levels_[abs_literal(literal) - 1];
    if (level > 0) {
      if (static_cast<std::size_t>(level) >= level_seen_.size())
        level_seen_.resize(static_cast<std::size_t>(level) + 1, 0);
      if (level_seen_[static_cast<std::size_t>(level)] != level_stamp_) {
        level_seen_[static_cast<std::size_t>(level)] = level_stamp_;
        ++lbd;
      }
    }
  }
}

int Solver::pick_branch_variable() {
  // Lazy heap: discard variables assigned since they were inserted.
  while (!heap_storage_.empty()) {
    const int variable = heap_storage_.front().variable;
    remove_heap_entry(variable);
    if (assignments_[static_cast<std::size_t>(variable)] == 0 &&
        variable_active_[static_cast<std::size_t>(variable)])
      return variable;
  }
  for (int variable = 0; variable < variable_count_; ++variable)
    if (assignments_[variable] == 0 && variable_active_[static_cast<std::size_t>(variable)])
      return variable;
  return -1;
}

void Solver::reduce_database() {
  struct Candidate { int clause; int tier; double quality; double recent_activity; };
  std::vector<Candidate> candidates;
  std::vector<std::uint8_t> locked(clauses_.size(), 0);
  for (int reason : reasons_)
    if (reason >= 0 && static_cast<std::size_t>(reason) < locked.size())
      locked[static_cast<std::size_t>(reason)] = 1;
  if (reduce_policy_ == ReducePolicy::Scope) {
    if (structural_metadata_.size() < clauses_.size()) structural_metadata_.resize(clauses_.size());
    for (int id : live_long_learned_) {
      if (structural_metadata_[static_cast<std::size_t>(id)].role_kinds == 0)
        compute_clause_metadata(id);
    }
  }
  // Exponential decay gives recent propagation activity a stronger signal
  // than lifetime usage while retaining a small amount of longer history.
  for (int id : live_long_learned_)
    clauses_[static_cast<std::size_t>(id)].recent_activity *= 0.5;
  candidates.reserve(live_long_learned_.size());
  for (int i : live_long_learned_) {
    const Clause& clause = clauses_[i];
    if (locked[i]) continue;
    if (reduce_policy_ == ReducePolicy::TieredLbd && clause.tier == ClauseTier::Core) continue;
    const double size = static_cast<double>(clause.size);
    double quality = 0.0; // larger means more disposable
    if (reduce_policy_ == ReducePolicy::Lbd) {
      quality = static_cast<double>(clause.lbd);
    } else if (reduce_policy_ == ReducePolicy::TieredLbd) {
      quality = static_cast<double>(clause.lbd);
    } else if (reduce_policy_ == ReducePolicy::Size) {
      quality = size;
    } else {
      const ClauseStructuralMetadata& metadata = structural_metadata_[static_cast<std::size_t>(i)];
      const double structural_cost = 1.0 + metadata.gate_scope + metadata.row_scope + metadata.role_kinds;
      const double literal_count = static_cast<double>(clause.size);
      double role_concentration = 0.0;
      for (int count : metadata.role_histogram) {
        const double fraction = count / literal_count;
        role_concentration += fraction * fraction;
      }
      const double utility = (1.0 + clause.recent_activity) /
                             ((1.0 + clause.lbd) * (1.0 + size) * structural_cost *
                              (1.0 + role_concentration));
      quality = -utility;
    }
    candidates.push_back({static_cast<int>(i),
        reduce_policy_ == ReducePolicy::TieredLbd ? static_cast<int>(clause.tier) : 0,
        quality, clause.recent_activity});
  }
  std::sort(candidates.begin(), candidates.end(), [](const Candidate& a, const Candidate& b) {
    if (a.tier != b.tier) return a.tier > b.tier;
    if (a.quality != b.quality) return a.quality > b.quality;
    if (a.recent_activity != b.recent_activity)
      return a.recent_activity < b.recent_activity;
    return a.clause < b.clause;
  });
  const std::size_t remove_count = candidates.size() / 2;
  for (std::size_t i = 0; i < remove_count; ++i) {
    Clause& clause = clauses_[candidates[i].clause];
    // Log the deletion so a DRUP checker drops the clause too; the checker
    // otherwise propagates over every lemma ever learned.
    if (proof_enabled_) {
      const ElapsedTimer timing(proof_timing_ ? &stats_.proof_record_ns : nullptr);
      proof_steps_.push_back({copy_clause_literals(candidates[i].clause), true});
      ++proof_deletions_;
    }
    if (lrup_enabled_) record_lrup_deletion(candidates[i].clause);
    clause.deleted = true;
    --active_clause_count_;
    ++stats_.deleted;
  }
  live_long_learned_.erase(std::remove_if(live_long_learned_.begin(),live_long_learned_.end(),
      [&](int id) { return clauses_[id].deleted; }),live_long_learned_.end());
  if (remove_count != 0) maybe_garbage_collect();
  ++reduce_round_;
  learned_since_reduce_ = 0;
  next_reduce_at_ += reduce_increment_ != 0 ? reduce_increment_
                                            : std::max<std::uint64_t>(1, next_reduce_at_ / 2);
}

void Solver::garbage_collect() {
  const std::size_t old_count = clauses_.size();
  std::vector<int> remap(old_count, -1);
  std::vector<Clause> compact_clauses;
  std::vector<ClauseStructuralMetadata> compact_metadata;
  std::vector<int> compact_literals;
  std::vector<ProofRef> compact_lrup_refs;
  compact_clauses.reserve(static_cast<std::size_t>(active_clause_count_));
  std::size_t live_literal_count = 0;
  for (const Clause& clause : clauses_) if (!clause.deleted) live_literal_count += clause.size;
  compact_literals.reserve(live_literal_count);
  if (!structural_metadata_.empty()) compact_metadata.reserve(static_cast<std::size_t>(active_clause_count_));
  if (lrup_enabled_) compact_lrup_refs.reserve(static_cast<std::size_t>(active_clause_count_));

  for (std::size_t old_id = 0; old_id < old_count; ++old_id) {
    const Clause& old_clause = clauses_[old_id];
    if (old_clause.deleted) continue;
    Clause moved = old_clause;
    moved.offset = compact_literals.size();
    compact_literals.insert(compact_literals.end(),
        literal_arena_.begin() + static_cast<std::ptrdiff_t>(old_clause.offset),
        literal_arena_.begin() + static_cast<std::ptrdiff_t>(old_clause.offset + old_clause.size));
    if (!structural_metadata_.empty())
      compact_metadata.push_back(structural_metadata_[old_id]);
    if (lrup_enabled_) compact_lrup_refs.push_back(lrup_refs_[old_id]);
    remap[old_id] = static_cast<int>(compact_clauses.size());
    compact_clauses.push_back(moved);
  }

  for (int& reason : reasons_) {
    if (reason < 0) continue;
    if (static_cast<std::size_t>(reason) >= remap.size() || remap[static_cast<std::size_t>(reason)] < 0)
      throw std::logic_error("garbage collection found a reason referencing a deleted clause");
    reason = remap[static_cast<std::size_t>(reason)];
  }
  for (int& id : live_long_learned_) {
    if (id < 0 || static_cast<std::size_t>(id) >= remap.size() || remap[static_cast<std::size_t>(id)] < 0)
      throw std::logic_error("garbage collection found an invalid live learned clause");
    id = remap[static_cast<std::size_t>(id)];
  }
  for (auto& entry : native_reason_clauses_) {
    const int old_id = entry.second;
    if (old_id < 0 || static_cast<std::size_t>(old_id) >= remap.size() ||
        remap[static_cast<std::size_t>(old_id)] < 0)
      throw std::logic_error("garbage collection found a deleted native reason");
    entry.second = remap[static_cast<std::size_t>(old_id)];
  }
  for (auto& unit : pending_root_units_) {
    const int old_id = unit.second;
    if (old_id < 0 || static_cast<std::size_t>(old_id) >= remap.size() ||
        remap[static_cast<std::size_t>(old_id)] < 0)
      throw std::logic_error("garbage collection found a deleted pending root unit");
    unit.second = remap[static_cast<std::size_t>(old_id)];
  }

  clauses_.swap(compact_clauses);
  lrup_refs_.swap(compact_lrup_refs);
  literal_arena_.swap(compact_literals);
  if (!structural_metadata_.empty()) structural_metadata_.swap(compact_metadata);
  active_clause_count_ = static_cast<int>(clauses_.size());
  if (clause_subsumption_) rebuild_clause_occurrences();

  // Compact each existing watch list in place. This preserves its order and
  // capacity while dropping stale entries and translating live descriptor
  // IDs. Rebuilding from clauses changes propagation order and needlessly
  // reallocates the lists after every collection.
  for (std::size_t list_index = 0; list_index < watches_.size(); ++list_index) {
    std::vector<Watcher>& list = watches_[list_index];
    const int watched_literal = (list_index & 1U)
        ? -static_cast<int>(list_index / 2 + 1)
        : static_cast<int>(list_index / 2 + 1);
    std::size_t write = 0;
    for (std::size_t read = 0; read < list.size(); ++read) {
      const Watcher old = list[read];
      if (old.clause < 0 || static_cast<std::size_t>(old.clause) >= remap.size()) continue;
      const int new_id = remap[static_cast<std::size_t>(old.clause)];
      if (new_id < 0) continue;
      Clause& clause = clauses_[static_cast<std::size_t>(new_id)];
      if (clause.size < 3) continue;
      int other = 0;
      if (clause.watch_literals[0] == watched_literal) other = clause.watch_literals[1];
      else if (clause.watch_literals[1] == watched_literal) other = clause.watch_literals[0];
      else continue; // stale watcher left behind after a prior watch move
      list[write++] = {new_id, other};
      ++stats_.watcher_clause_remaps;
    }
    list.resize(write);
  }
  for (std::size_t list_index = 0; list_index < binary_watches_.size(); ++list_index) {
    std::vector<BinaryImplication>& list = binary_watches_[list_index];
    const int falsified_literal = (list_index & 1U)
        ? -static_cast<int>(list_index / 2 + 1)
        : static_cast<int>(list_index / 2 + 1);
    std::size_t write = 0;
    for (std::size_t read = 0; read < list.size(); ++read) {
      const BinaryImplication old = list[read];
      if (old.reason < 0 || static_cast<std::size_t>(old.reason) >= remap.size()) continue;
      const int new_id = remap[static_cast<std::size_t>(old.reason)];
      if (new_id < 0) continue;
      const Clause& clause = clauses_[static_cast<std::size_t>(new_id)];
      if (clause.size != 2) continue;
      const int first = clause_literal(new_id, 0);
      const int second = clause_literal(new_id, 1);
      const bool forward = -first == falsified_literal && second == old.implied;
      const bool reverse = -second == falsified_literal && first == old.implied;
      if (!forward && !reverse) continue;
      list[write++] = {old.implied, new_id};
      ++stats_.binary_clause_remaps;
    }
    list.resize(write);
  }
  ++stats_.garbage_collections;
  stats_.clauses_relocated += clauses_.size();
}

void Solver::maybe_garbage_collect() {
  std::size_t total_bytes = clauses_.size() * sizeof(Clause) +
                            literal_arena_.size() * sizeof(int) +
                            structural_metadata_.size() * sizeof(ClauseStructuralMetadata);
  if (total_bytes == 0) return;
  std::size_t dead_bytes = 0;
  for (const Clause& clause : clauses_) {
    if (clause.deleted)
      dead_bytes += sizeof(Clause) + clause.size * sizeof(int) +
                    (structural_metadata_.empty() ? 0 : sizeof(ClauseStructuralMetadata));
  }
  // Repack after roughly one quarter of the descriptor/arena payload has
  // become dead. Binary implication simplification still collects immediately
  // because binary watch entries are the propagation representation itself.
  if (dead_bytes >= (total_bytes + 3) / 4) garbage_collect();
}

void Solver::rebuild_clause_occurrences() {
  clause_occurrences_.assign(static_cast<std::size_t>(variable_count_) * 2, {});
  for (std::size_t id = 0; id < clauses_.size(); ++id) {
    const Clause& clause = clauses_[id];
    if (clause.deleted) continue;
    for (std::size_t position = 0; position < clause.size; ++position) {
      const int literal = clause_literal(static_cast<int>(id), position);
      clause_occurrences_[static_cast<std::size_t>(literal_index(literal))].push_back(
          static_cast<int>(id));
    }
  }
}

bool Solver::subsumed_by_existing(const std::vector<int>& literals) const {
  if (literals.empty()) return false;
  const std::vector<int>* candidates = nullptr;
  for (int literal : literals) {
    const auto& occurrences =
        clause_occurrences_[static_cast<std::size_t>(literal_index(literal))];
    if (!occurrences.empty() &&
        (!candidates || occurrences.size() < candidates->size()))
      candidates = &occurrences;
  }
  if (!candidates) return false;
  for (int id : *candidates) {
    const Clause& clause = clauses_[static_cast<std::size_t>(id)];
    if (clause.deleted || clause.size > literals.size()) continue;
    bool subset = true;
    for (std::size_t position = 0; position < clause.size; ++position) {
      const int literal = clause_literal(id, position);
      if (std::find(literals.begin(), literals.end(), literal) == literals.end()) {
        subset = false;
        break;
      }
    }
    if (subset) return true;
  }
  return false;
}

void Solver::simplify_binary_implications() {
  binary_implication_simplification_pending_ = false;
  struct Edge { int target; int clause; };
  const std::size_t node_count = watches_.size();
  std::vector<std::vector<Edge>> graph(node_count);
  for (std::size_t id = 0; id < clauses_.size(); ++id) {
    const Clause& clause = clauses_[id];
    if (clause.deleted || clause.size != 2) continue;
    const int first = clause_literal(static_cast<int>(id), 0);
    const int second = clause_literal(static_cast<int>(id), 1);
    graph[static_cast<std::size_t>(literal_index(-first))].push_back(
        {literal_index(second), static_cast<int>(id)});
    graph[static_cast<std::size_t>(literal_index(-second))].push_back(
        {literal_index(first), static_cast<int>(id)});
  }
  // Stamped visit marks and one queue are reused by every BFS; allocating a
  // node_count-sized vector per binary clause dominated this pass.
  std::vector<std::uint32_t> seen(node_count, 0);
  std::uint32_t stamp = 0;
  std::vector<int> queue;
  queue.reserve(node_count);
  auto reachable_without = [&](int source, int target, int excluded_clause) {
    ++stamp;
    queue.clear();
    seen[static_cast<std::size_t>(source)] = stamp;
    queue.push_back(source);
    for (std::size_t head = 0; head < queue.size(); ++head) {
      const int node = queue[head];
      for (const Edge& edge : graph[static_cast<std::size_t>(node)]) {
        if (edge.clause == excluded_clause || clauses_[static_cast<std::size_t>(edge.clause)].deleted)
          continue;
        if (edge.target == target) return true;
        if (seen[static_cast<std::size_t>(edge.target)] != stamp) {
          seen[static_cast<std::size_t>(edge.target)] = stamp;
          queue.push_back(edge.target);
        }
      }
    }
    return false;
  };
  // One pass over reasons instead of an O(V) reason scan per clause.
  std::vector<std::uint8_t> locked(clauses_.size(), 0);
  for (int reason : reasons_)
    if (reason >= 0) locked[static_cast<std::size_t>(reason)] = 1;

  bool changed = false;
  for (std::size_t id = 0; id < clauses_.size(); ++id) {
    Clause& clause = clauses_[id];
    // Native reasons stay: native_reason_clauses_ maps to them, and deleting
    // one made garbage_collect throw "found a deleted native reason". They
    // remain valid edges because the native propagator enforces them.
    if (clause.deleted || clause.size != 2 || locked[id] || clause.native_reason) continue;
    const int first = clause_literal(static_cast<int>(id), 0);
    const int second = clause_literal(static_cast<int>(id), 1);
    // A path -first -> second or -second -> first is an implication proof of
    // the clause using only other binary clauses. The excluded clause ID is
    // omitted from both directions, so the check cannot justify itself.
    if (reachable_without(literal_index(-first), literal_index(second), static_cast<int>(id)) ||
        reachable_without(literal_index(-second), literal_index(first), static_cast<int>(id))) {
      if (lrup_enabled_) record_lrup_deletion(static_cast<int>(id));
      clause.deleted = true;
      --active_clause_count_;
      ++stats_.binary_clauses_simplified;
      changed = true;
    }
  }
  if (changed) garbage_collect();
}

void Solver::collect_assumption_core_from_variable(
    int start, std::vector<std::uint8_t>& seen) {
  // Explicit stack: the implication chain can be as long as the trail, which
  // overflowed the native stack when this walk was recursive.
  std::vector<int> stack{start};
  while (!stack.empty()) {
    const int variable = stack.back();
    stack.pop_back();
    if (variable < 0 || variable >= variable_count_ ||
        seen[static_cast<std::size_t>(variable)]) continue;
    seen[static_cast<std::size_t>(variable)] = 1;
    const int level = levels_[static_cast<std::size_t>(variable)];
    if (level <= 0) continue;
    const int reason = reasons_[static_cast<std::size_t>(variable)];
    if (reason < 0) {
      if (static_cast<std::size_t>(level) < assumption_by_level_.size()) {
        const int assumption = assumption_by_level_[static_cast<std::size_t>(level)];
        if (assumption != 0 &&
            std::find(assumption_core_.begin(), assumption_core_.end(), assumption) ==
                assumption_core_.end())
          assumption_core_.push_back(assumption);
      }
      continue;
    }
    // Reverse push + mark-at-pop reproduces the recursive pre-order, so the
    // reported core keeps its previous order.
    for (int position = clause_size(reason) - 1; position >= 0; --position) {
      const int literal = clause_literal(reason, static_cast<std::size_t>(position));
      if (literal_value(literal) < 0) stack.push_back(abs_literal(literal) - 1);
    }
  }
}

void Solver::collect_assumption_core_from_clause(int clause) {
  if (clause < 0) return;
  std::vector<std::uint8_t> seen(static_cast<std::size_t>(variable_count_), 0);
  for (int position = 0; position < clause_size(clause); ++position) {
    const int literal = clause_literal(clause, static_cast<std::size_t>(position));
    if (literal_value(literal) < 0)
      collect_assumption_core_from_variable(abs_literal(literal) - 1, seen);
  }
}

Result Solver::solve(const std::vector<int>& assumptions) {
  const ElapsedTimer search_timing(proof_timing_ ? &stats_.search_ns : nullptr,
                                  proof_timing_ ? &stats_.proof_record_ns : nullptr);
  for (int literal : assumptions)
    if (literal < -kMaxVariable || literal > kMaxVariable)
      throw std::invalid_argument("assumption exceeds the supported watch index range");
  const Result result = solve_internal(assumptions);
  if (result != Result::Unsat || !proof_enabled_) return result;
  const ElapsedTimer proof_timing(proof_timing_ ? &stats_.proof_record_ns : nullptr);
  // Log what this UNSAT proves. Every UNSAT path in solve_internal ends in a
  // conflict found by propagating the assumptions over the clauses and the
  // remaining learned clauses, so the negated assumptions
  // form a RUP lemma. Without assumptions, or once the clauses themselves are
  // refuted, the lemma is the empty clause.
  std::vector<int> lemma;
  if (consistent_)
    for (int literal : assumptions)
      if (literal != 0 && std::find(lemma.begin(), lemma.end(), -literal) == lemma.end())
        lemma.push_back(-literal);
  if (!proof_steps_.empty() && proof_steps_.back().literals.empty()) return result;
  proof_steps_.push_back({std::move(lemma), false});
  ++proof_extra_;
  return result;
}

Result Solver::solve_internal(const std::vector<int>& assumptions) {
  model_.clear();
  assumption_core_.clear();
  assumption_by_level_.assign(1, 0);
  last_call_unsat_ = false;
  last_result_ = static_cast<int>(Result::Unknown);
  if (!consistent_) {
    last_call_unsat_ = true;
    last_result_ = static_cast<int>(Result::Unsat);
    return Result::Unsat;
  }
  cancel_until(0);
  if (binary_implication_simplification_ && binary_implication_simplification_pending_)
    simplify_binary_implications();
  if (scope_metadata_dirty_) {
    for (std::size_t id = 0; id < clauses_.size(); ++id)
      compute_clause_metadata(static_cast<int>(id));
    scope_metadata_dirty_ = false;
  }
  // Units learned under assumptions were undone by the last backtrack; they
  // are consequences of the clauses alone, so they hold at level 0.
  for (const auto& unit : pending_root_units_) {
    if (fast_value(unit.first) < 0) {
      if (lrup_enabled_) record_lrup_conflict(unit.second);
      consistent_ = false;
      last_call_unsat_ = true;
      last_result_ = static_cast<int>(Result::Unsat);
      pending_root_units_.clear();
      return Result::Unsat;
    }
    enqueue(unit.first, unit.second);
  }
  pending_root_units_.clear();
  const std::uint64_t start_conflicts = stats_.conflicts;
  const std::uint64_t start_propagations = stats_.propagations;

  int conflict = propagate();
  if (conflict == kInterrupted) return Result::Unknown;
  if (conflict >= 0) {
    if (lrup_enabled_) record_lrup_conflict(conflict);
    consistent_ = false;
    last_call_unsat_ = true;
    last_result_ = static_cast<int>(Result::Unsat);
    return Result::Unsat;
  }

  for (int literal : assumptions) {
    if (literal == 0) continue;
    ensure_variable(abs_literal(literal));
    const int value = literal_value(literal);
    if (value > 0) continue;
    if (value < 0) {
      std::vector<std::uint8_t> seen(static_cast<std::size_t>(variable_count_), 0);
      collect_assumption_core_from_variable(abs_literal(literal) - 1, seen);
      assumption_core_.push_back(literal);
      // The reason forces -literal. Under the attempted assumption that
      // clause is false, once its other literals have been propagated.
      if (lrup_enabled_) record_lrup_conflict(reasons_[abs_literal(literal) - 1], assumptions);
      cancel_until(0);
      last_call_unsat_ = true;
      last_result_ = static_cast<int>(Result::Unsat);
      return Result::Unsat;
    }
    new_decision_level();
    if (assumption_by_level_.size() <= static_cast<std::size_t>(decision_level()))
      assumption_by_level_.resize(static_cast<std::size_t>(decision_level()) + 1, 0);
    assumption_by_level_[static_cast<std::size_t>(decision_level())] = literal;
    if (!enqueue(literal, -1)) {
      assumption_core_.push_back(literal);
      if (lrup_enabled_) record_lrup_conflict(reasons_[abs_literal(literal) - 1], assumptions);
      cancel_until(0);
      last_call_unsat_ = true;
      last_result_ = static_cast<int>(Result::Unsat);
      return Result::Unsat;
    }
    conflict = propagate();
    if (conflict == kInterrupted) {
      cancel_until(0);
      return Result::Unknown;
    }
    if (conflict >= 0) {
      collect_assumption_core_from_clause(conflict);
      if (lrup_enabled_) record_lrup_conflict(conflict, assumptions);
      cancel_until(0);
      last_call_unsat_ = true;
      last_result_ = static_cast<int>(Result::Unsat);
      return Result::Unsat;
    }
  }
  const int assumption_level = decision_level();
  conflicts_since_restart_ = 0;

  while (true) {
    if (interrupted_.load(std::memory_order_relaxed)) {
      cancel_until(0);
      return Result::Unknown;
    }
    conflict = propagate();
    if (conflict == kInterrupted) {
      cancel_until(0);
      return Result::Unknown;
    }
    if (conflict >= 0) {
      ++stats_.conflicts;
      ++conflicts_since_restart_;
      note_clause_use(conflict);
      if (decision_level() <= assumption_level) {
        // A level-0 conflict refutes the clauses themselves, including when
        // every assumption was already true and opened no level. Test the
        // level before backtracking: after cancel_until(0) it is always 0, and
        // testing it there marked the solver inconsistent after any conflict
        // under assumptions, so every later incremental solve returned UNSAT.
        const bool root_conflict = decision_level() == 0;
        collect_assumption_core_from_clause(conflict);
        if (lrup_enabled_) {
          if (root_conflict) record_lrup_conflict(conflict);
          else record_lrup_conflict(conflict, assumptions);
        }
        cancel_until(0);
        last_call_unsat_ = true;
        last_result_ = static_cast<int>(Result::Unsat);
        if (root_conflict) consistent_ = false;
        return Result::Unsat;
      }

      std::vector<int>& learned_clause = learned_scratch_;
      int backtrack_level = 0;
      int lbd = 0;
      analyze(conflict, learned_clause, backtrack_level, lbd);
      const ProofRef proof_ref = lrup_enabled_
          ? record_lrup(learned_clause, copy_clause_literals(conflict), lrup_refs_[conflict], true)
          : 0;
      cancel_until(std::max(backtrack_level, assumption_level));
      const int learned_id = attach_clause(learned_clause, true, lbd, true, proof_ref);
      record_learned_lbd(lbd);
      if (clause_size(learned_id) == 1) {
        if (decision_level() > 0)
          pending_root_units_.emplace_back(clause_literal(learned_id, 0), learned_id);
        if (!enqueue(clause_literal(learned_id, 0), learned_id)) {
          if (lrup_enabled_) {
            collect_assumption_core_from_clause(learned_id);
            record_lrup_conflict(learned_id, assumptions);
          }
          cancel_until(0);
          last_call_unsat_ = true;
          last_result_ = static_cast<int>(Result::Unsat);
          return Result::Unsat;
        }
      } else if (!enqueue(clause_literal(learned_id, 0), learned_id)) {
        if (lrup_enabled_) {
          collect_assumption_core_from_clause(learned_id);
          record_lrup_conflict(learned_id, assumptions);
        }
        cancel_until(0);
        last_call_unsat_ = true;
        last_result_ = static_cast<int>(Result::Unsat);
        return Result::Unsat;
      }
      decay_activities();

      if (learned_since_reduce_ >= next_reduce_at_) reduce_database();
      const bool dynamic_lbd_restart = restart_policy_ == RestartPolicy::DynamicLbd &&
          conflicts_since_restart_ >= dynamic_restart_min_conflicts_ &&
          recent_lbd_count_ == recent_lbd_window_.size() &&
          static_cast<double>(recent_lbd_sum_) / static_cast<double>(recent_lbd_count_) >
              1.25 * global_lbd_average_;
      const bool scheduled_restart = restart_policy_ != RestartPolicy::DynamicLbd &&
                                     conflicts_since_restart_ >= restart_interval_;
      if (dynamic_lbd_restart || scheduled_restart) {
        cancel_until(assumption_level);
        ++stats_.restarts;
        conflicts_since_restart_ = 0;
        if (restart_policy_ == RestartPolicy::Luby) {
          ++restart_index_;
          const std::uint64_t factor = luby_value(restart_index_);
          restart_interval_ = factor > std::numeric_limits<std::uint64_t>::max() / 100
                                  ? std::numeric_limits<std::uint64_t>::max()
                                  : 100 * factor;
        } else {
          restart_interval_ += std::max<std::uint64_t>(100, restart_interval_ / 2);
        }
      }
      if ((conflict_limit_ && stats_.conflicts - start_conflicts >= conflict_limit_) ||
          (propagation_limit_ && stats_.propagations - start_propagations >= propagation_limit_)) {
        cancel_until(0);
        return Result::Unknown;
      }
      continue;
    }

    if ((conflict_limit_ && stats_.conflicts - start_conflicts >= conflict_limit_) ||
        (propagation_limit_ && stats_.propagations - start_propagations >= propagation_limit_)) {
      cancel_until(0);
      return Result::Unknown;
    }
    const int variable = pick_branch_variable();
    if (variable < 0) {
      model_.resize(variable_count_);
      for (int v = 0; v < variable_count_; ++v)
        model_[v] = assignments_[v] > 0 ? v + 1 : -(v + 1);
      cancel_until(0);
      last_result_ = static_cast<int>(Result::Sat);
      return Result::Sat;
    }
    ++stats_.decisions;
    new_decision_level();
    const int decision = saved_phase_[variable] >= 0 ? variable + 1 : -(variable + 1);
    enqueue(decision, -1);
  }
}

void Solver::interrupt() { interrupted_.store(true, std::memory_order_relaxed); }
void Solver::clear_interrupt() { interrupted_.store(false, std::memory_order_relaxed); }
int Solver::variable_count() const { return variable_count_; }
int Solver::clause_count() const { return active_clause_count_; }
const std::vector<int>& Solver::model() const { return model_; }
const std::vector<int>& Solver::assumption_core() const { return assumption_core_; }
Stats Solver::stats() const { return stats_; }

std::string Solver::format_clause(const std::vector<int>& clause) {
  std::string output;
  char buffer[16];
  for (int literal : clause) {
    const auto end = std::to_chars(buffer, buffer + sizeof(buffer), literal).ptr;
    output.append(buffer, end);
    output.push_back(' ');
  }
  output += "0\n";
  return output;
}

std::string Solver::format_proof() const {
  std::string proof;
  for (const auto& step : proof_steps_) {
    if (step.deletion) proof += "d ";
    proof += format_clause(step.literals);
  }
  return proof;
}

std::string Solver::drup_proof() const {
  if (!proof_enabled_ || !last_call_unsat_) return {};
  std::string proof = format_proof();
  // solve() logged the final lemma: the empty clause after a refutation without
  // assumptions, or the negated assumptions after a cube refutation.
  return proof;
}

std::string Solver::drup_lemmas() const { return format_proof(); }

void Solver::write_lrup(std::ostream& output) const {
  if (!lrup_enabled_ || !last_call_unsat_ || lrup_steps_.empty() ||
      lrup_steps_.back().deletion != 0)
    throw std::logic_error("no complete LRUP refutation is available");
  write_lrup_steps(output, static_cast<std::size_t>(input_clause_count_), lrup_steps_);
}

std::vector<DrupStep> Solver::take_drup_steps() && {
  proof_enabled_ = false;
  return std::move(proof_steps_);
}

std::vector<LrupStep> Solver::take_lrup_steps() && {
  lrup_enabled_ = false;
  return std::move(lrup_steps_);
}

} // namespace synsat

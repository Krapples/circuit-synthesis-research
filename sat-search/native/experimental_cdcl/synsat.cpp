#include "synsat.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <set>
#include <sstream>
#include <stdexcept>
#include <tuple>

namespace synsat {

struct Solver::Clause {
  std::vector<int> literals;
  bool learned = false;
  bool deleted = false;
  int lbd = 0;
  std::uint64_t reason_uses = 0;
  int gate_scope = 0;
  int row_scope = 0;
  int role_kinds = 0;
  std::array<int, 7> role_histogram{};
};

namespace {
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

void Solver::ensure_variable(int variable) {
  if (variable <= variable_count_) return;
  const int old_count = variable_count_;
  variable_count_ = variable;
  assignments_.resize(variable_count_, 0);
  levels_.resize(variable_count_, 0);
  reasons_.resize(variable_count_, -1);
  seen_.resize(variable_count_, 0);
  variable_activity_.resize(variable_count_, 0.0);
  variable_version_.resize(variable_count_, 0);
  saved_phase_.resize(variable_count_, 1);
  variable_scope_.resize(variable_count_);
  watches_.resize(static_cast<std::size_t>(variable_count_) * 2);
  for (int v = old_count; v < variable_count_; ++v) add_heap_entry(v);
}

void Solver::add_heap_entry(int variable) {
  if (variable < 0 || variable >= variable_count_ || assignments_[variable] != 0) return;
  ++variable_version_[variable];
  heap_storage_.push_back({variable_activity_[variable], variable_version_[variable], variable});
  std::push_heap(heap_storage_.begin(), heap_storage_.end(), HeapLess{});
}

int Solver::decision_level() const { return static_cast<int>(trail_limits_.size()); }

int Solver::literal_value(int literal) const {
  if (literal == 0) return 0;
  const int variable = abs_literal(literal) - 1;
  if (variable < 0 || variable >= variable_count_) return 0;
  const int value = assignments_[variable];
  return literal > 0 ? value : -value;
}

int Solver::literal_index(int literal) const {
  const int variable = abs_literal(literal) - 1;
  return 2 * variable + (literal < 0 ? 1 : 0);
}

bool Solver::enqueue(int literal, int reason_clause) {
  const int value = literal_value(literal);
  if (value > 0) return true;
  if (value < 0) return false;
  const int variable = abs_literal(literal) - 1;
  assignments_[variable] = static_cast<std::int8_t>(literal > 0 ? 1 : -1);
  levels_[variable] = decision_level();
  reasons_[variable] = reason_clause;
  saved_phase_[variable] = assignments_[variable];
  trail_.push_back(literal);
  if (reason_clause >= 0) ++stats_.propagations;
  return true;
}

int Solver::attach_clause(std::vector<int> literals, bool learned, int lbd) {
  Clause clause;
  clause.literals = std::move(literals);
  clause.learned = learned;
  clause.lbd = lbd;

  std::set<int> gates;
  std::set<int> rows;
  std::array<bool, 7> roles{};
  for (int literal : clause.literals) {
    const int variable = abs_literal(literal) - 1;
    if (variable < 0 || variable >= variable_count_) continue;
    const VariableScope& scope = variable_scope_[variable];
    const int role = static_cast<int>(scope.role);
    if (role >= 0 && role < static_cast<int>(roles.size())) {
      roles[role] = true;
      ++clause.role_histogram[static_cast<std::size_t>(role)];
    }
    if (scope.gate >= 0) gates.insert(scope.gate);
    if (scope.row >= 0) rows.insert(scope.row);
  }
  clause.gate_scope = static_cast<int>(gates.size());
  clause.row_scope = static_cast<int>(rows.size());
  clause.role_kinds = static_cast<int>(std::count(roles.begin(), roles.end(), true));

  const int id = static_cast<int>(clauses_.size());
  clauses_.push_back(std::move(clause));
  ++active_clause_count_;
  if (learned) {
    ++stats_.learned;
    ++learned_since_reduce_;
    if (proof_enabled_) proof_learned_.push_back(clauses_[id].literals);
  }
  if (clauses_[id].literals.size() >= 2) {
    watches_[literal_index(clauses_[id].literals[0])].push_back(id);
    watches_[literal_index(clauses_[id].literals[1])].push_back(id);
  }
  return id;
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
    }
    if (satisfied) return true;
    literals.swap(reduced);
  }

  if (literals.empty()) {
    consistent_ = false;
    return false;
  }
  const int id = attach_clause(std::move(literals), false, 0);
  if (clauses_[id].literals.size() == 1 && !enqueue(clauses_[id].literals[0], id)) {
    consistent_ = false;
    return false;
  }
  return true;
}

void Solver::set_variable_scope(int variable, VariableScope scope) {
  if (variable <= 0) return;
  ensure_variable(variable);
  variable_scope_[variable - 1] = scope;
}

void Solver::set_reduce_policy(ReducePolicy policy) { reduce_policy_ = policy; }
void Solver::set_reduce_interval(std::uint64_t learned_clause_interval) {
  next_reduce_at_ = std::max<std::uint64_t>(1, learned_clause_interval);
}
void Solver::set_restart_policy(RestartPolicy policy) {
  restart_policy_ = policy;
  restart_index_ = 1;
  restart_interval_ = 100;
}
void Solver::set_proof_enabled(bool enabled) {
  // Refuse an incomplete log if proof recording starts after prior learning or
  // resumes after learning was omitted while recording was disabled.
  if (enabled && proof_learned_.size() != stats_.learned) {
    proof_enabled_ = false;
    return;
  }
  proof_enabled_ = enabled;
}
void Solver::set_limits(std::uint64_t conflict_limit, std::uint64_t propagation_limit) {
  conflict_limit_ = conflict_limit;
  propagation_limit_ = propagation_limit;
}

int Solver::propagate() {
  std::uint64_t visited = 0;
  while (queue_head_ < trail_.size()) {
    if (interrupted_.load(std::memory_order_relaxed)) return kInterrupted;
    const int assigned = trail_[queue_head_++];
    const int falsified = -assigned;
    std::vector<int>& list = watches_[literal_index(falsified)];
    std::size_t read = 0;
    std::size_t write = 0;
    while (read < list.size()) {
      if (((visited++) & 4095U) == 0U && interrupted_.load(std::memory_order_relaxed)) {
        while (read < list.size()) list[write++] = list[read++];
        list.resize(write);
        return kInterrupted;
      }
      const int clause_id = list[read++];
      Clause& clause = clauses_[clause_id];
      if (clause.deleted || clause.literals.size() < 2) continue;

      int watched = -1;
      if (clause.literals[0] == falsified) watched = 0;
      else if (clause.literals[1] == falsified) watched = 1;
      if (watched < 0) continue; // stale entry after a watch move
      const int other_position = 1 - watched;
      const int other = clause.literals[other_position];
      if (literal_value(other) > 0) {
        list[write++] = clause_id;
        continue;
      }

      bool moved = false;
      for (std::size_t k = 2; k < clause.literals.size(); ++k) {
        if (literal_value(clause.literals[k]) >= 0) {
          std::swap(clause.literals[watched], clause.literals[k]);
          watches_[literal_index(clause.literals[watched])].push_back(clause_id);
          moved = true;
          break;
        }
      }
      if (moved) continue;

      list[write++] = clause_id;
      if (literal_value(other) < 0) {
        while (read < list.size()) list[write++] = list[read++];
        list.resize(write);
        return clause_id;
      }
      ++clause.reason_uses;
      ++stats_.reason_uses;
      if (!enqueue(other, clause_id)) {
        while (read < list.size()) list[write++] = list[read++];
        list.resize(write);
        return clause_id;
      }
    }
    list.resize(write);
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
    add_heap_entry(variable);
  }
  trail_.resize(target);
  trail_limits_.resize(static_cast<std::size_t>(level));
  queue_head_ = std::min(queue_head_, trail_.size());
}

void Solver::bump_variable(int variable) {
  variable_activity_[variable] += variable_increment_;
  ++variable_version_[variable];
  if (assignments_[variable] == 0) {
    heap_storage_.push_back({variable_activity_[variable], variable_version_[variable], variable});
    std::push_heap(heap_storage_.begin(), heap_storage_.end(), HeapLess{});
  }
  if (variable_activity_[variable] > 1e100) {
    for (double& activity : variable_activity_) activity *= 1e-100;
    variable_increment_ *= 1e-100;
  }
}

void Solver::decay_activities() {
  variable_increment_ *= 1.0 / 0.95;
}

void Solver::analyze(int conflict_clause, std::vector<int>& learned_clause,
                     int& backtrack_level, int& lbd) {
  learned_clause.clear();
  learned_clause.push_back(0); // asserting literal is filled at the end
  int paths_at_current_level = 0;
  int pivot = 0;
  int trail_index = static_cast<int>(trail_.size()) - 1;
  int clause_id = conflict_clause;
  std::vector<int> touched;

  do {
    Clause& clause = clauses_[clause_id];
    for (int literal : clause.literals) {
      if (pivot != 0 && abs_literal(literal) == abs_literal(pivot)) continue;
      const int variable = abs_literal(literal) - 1;
      if (seen_[variable] || levels_[variable] == 0) continue;
      seen_[variable] = 1;
      touched.push_back(variable);
      bump_variable(variable);
      if (levels_[variable] == decision_level()) {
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

  std::set<int> levels;
  for (int literal : learned_clause) {
    const int level = levels_[abs_literal(literal) - 1];
    if (level > 0) levels.insert(level);
  }
  lbd = static_cast<int>(levels.size());
}

int Solver::pick_branch_variable() {
  while (!heap_storage_.empty()) {
    std::pop_heap(heap_storage_.begin(), heap_storage_.end(), HeapLess{});
    const HeapEntry entry = heap_storage_.back();
    heap_storage_.pop_back();
    if (entry.variable < 0 || entry.variable >= variable_count_) continue;
    if (assignments_[entry.variable] != 0) continue;
    if (entry.version != variable_version_[entry.variable]) continue;
    return entry.variable;
  }
  for (int variable = 0; variable < variable_count_; ++variable)
    if (assignments_[variable] == 0) return variable;
  return -1;
}

bool Solver::clause_locked(int clause) const {
  for (int reason : reasons_) if (reason == clause) return true;
  return false;
}

void Solver::reduce_database() {
  struct Candidate { int clause; double quality; };
  std::vector<Candidate> candidates;
  for (std::size_t i = 0; i < clauses_.size(); ++i) {
    const Clause& clause = clauses_[i];
    if (!clause.learned || clause.deleted || clause.literals.size() <= 2 || clause_locked(static_cast<int>(i))) continue;
    const double size = static_cast<double>(clause.literals.size());
    double quality = 0.0; // larger means more disposable
    if (reduce_policy_ == ReducePolicy::Lbd) {
      quality = static_cast<double>(clause.lbd);
    } else if (reduce_policy_ == ReducePolicy::Size) {
      quality = size;
    } else {
      const double structural_cost = 1.0 + clause.gate_scope + clause.row_scope + clause.role_kinds;
      const double literal_count = static_cast<double>(clause.literals.size());
      double role_concentration = 0.0;
      for (int count : clause.role_histogram) {
        const double fraction = count / literal_count;
        role_concentration += fraction * fraction;
      }
      const double utility = (1.0 + clause.reason_uses) /
                             ((1.0 + clause.lbd) * (1.0 + size) * structural_cost *
                              (1.0 + role_concentration));
      quality = -utility;
    }
    candidates.push_back({static_cast<int>(i), quality});
  }
  std::sort(candidates.begin(), candidates.end(), [](const Candidate& a, const Candidate& b) {
    if (a.quality != b.quality) return a.quality > b.quality;
    return a.clause < b.clause;
  });
  const std::size_t remove_count = candidates.size() / 2;
  for (std::size_t i = 0; i < remove_count; ++i) {
    Clause& clause = clauses_[candidates[i].clause];
    clause.deleted = true;
    --active_clause_count_;
    ++stats_.deleted;
  }
  ++reduce_round_;
  learned_since_reduce_ = 0;
  next_reduce_at_ += std::max<std::uint64_t>(1, next_reduce_at_ / 2);
}

Result Solver::solve(const std::vector<int>& assumptions) {
  model_.clear();
  last_call_unsat_ = false;
  last_result_ = static_cast<int>(Result::Unknown);
  if (!consistent_) {
    last_call_unsat_ = true;
    last_result_ = static_cast<int>(Result::Unsat);
    return Result::Unsat;
  }
  cancel_until(0);
  const std::uint64_t start_conflicts = stats_.conflicts;
  const std::uint64_t start_propagations = stats_.propagations;

  int conflict = propagate();
  if (conflict == kInterrupted) return Result::Unknown;
  if (conflict >= 0) {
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
      cancel_until(0);
      last_call_unsat_ = true;
      last_result_ = static_cast<int>(Result::Unsat);
      return Result::Unsat;
    }
    new_decision_level();
    if (!enqueue(literal, -1)) {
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
      ++clauses_[conflict].reason_uses;
      ++stats_.reason_uses;
      if (decision_level() <= assumption_level) {
        cancel_until(0);
        last_call_unsat_ = true;
        last_result_ = static_cast<int>(Result::Unsat);
        if (assumptions.empty()) consistent_ = false;
        return Result::Unsat;
      }

      std::vector<int> learned_clause;
      int backtrack_level = 0;
      int lbd = 0;
      analyze(conflict, learned_clause, backtrack_level, lbd);
      cancel_until(std::max(backtrack_level, assumption_level));
      const int learned_id = attach_clause(std::move(learned_clause), true, lbd);
      Clause& learned = clauses_[learned_id];
      if (learned.literals.size() == 1) {
        if (!enqueue(learned.literals[0], learned_id)) {
          cancel_until(0);
          last_call_unsat_ = true;
          last_result_ = static_cast<int>(Result::Unsat);
          return Result::Unsat;
        }
      } else if (!enqueue(learned.literals[0], learned_id)) {
        cancel_until(0);
        last_call_unsat_ = true;
        last_result_ = static_cast<int>(Result::Unsat);
        return Result::Unsat;
      }
      decay_activities();

      if (learned_since_reduce_ >= next_reduce_at_) reduce_database();
      if (conflicts_since_restart_ >= restart_interval_) {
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
Stats Solver::stats() const { return stats_; }

std::string Solver::format_clause(const std::vector<int>& clause) {
  std::ostringstream output;
  for (int literal : clause) output << literal << ' ';
  output << "0\n";
  return output.str();
}

std::string Solver::drup_proof() const {
  if (!proof_enabled_ || !last_call_unsat_) return {};
  std::string proof;
  for (const std::vector<int>& clause : proof_learned_) proof += format_clause(clause);
  proof += "0\n";
  return proof;
}

} // namespace synsat

#pragma once

#include <atomic>
#include <cstdint>
#include <string>
#include <vector>

namespace synsat {

enum class Result : int { Unknown = 0, Sat = 10, Unsat = 20 };
enum class ReducePolicy : int { Lbd = 0, Size = 1, Scope = 2 };
enum class RestartPolicy : int { Geometric = 0, Luby = 1 };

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

struct Stats {
  std::uint64_t conflicts = 0;
  std::uint64_t decisions = 0;
  std::uint64_t propagations = 0;
  std::uint64_t restarts = 0;
  std::uint64_t learned = 0;
  std::uint64_t deleted = 0;
  std::uint64_t reason_uses = 0;
};

class Solver {
public:
  Solver();
  ~Solver();

  bool add_clause(const std::vector<int>& clause);
  void set_variable_scope(int variable, VariableScope scope);
  void set_reduce_policy(ReducePolicy policy);
  void set_reduce_interval(std::uint64_t learned_clause_interval);
  void set_restart_policy(RestartPolicy policy);
  void set_proof_enabled(bool enabled);
  void set_limits(std::uint64_t conflict_limit, std::uint64_t propagation_limit);

  Result solve(const std::vector<int>& assumptions = {});
  void interrupt();
  void clear_interrupt();

  int variable_count() const;
  int clause_count() const;
  const std::vector<int>& model() const;
  Stats stats() const;
  std::string drup_proof() const;

private:
  struct Clause;
  struct HeapEntry {
    double activity = 0.0;
    std::uint64_t version = 0;
    int variable = -1;
  };
  struct HeapLess {
    bool operator()(const HeapEntry& left, const HeapEntry& right) const {
      if (left.activity != right.activity) return left.activity < right.activity;
      return left.variable > right.variable;
    }
  };

  int decision_level() const;
  int literal_value(int literal) const;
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
  int attach_clause(std::vector<int> literals, bool learned, int lbd);
  void reduce_database();
  bool clause_locked(int clause) const;
  void ensure_variable(int variable);
  void add_heap_entry(int variable);
  static std::string format_clause(const std::vector<int>& clause);

  int variable_count_ = 0;
  int input_clause_count_ = 0;
  int active_clause_count_ = 0;
  bool consistent_ = true;
  bool proof_enabled_ = false;
  bool last_call_unsat_ = false;
  ReducePolicy reduce_policy_ = ReducePolicy::Lbd;
  RestartPolicy restart_policy_ = RestartPolicy::Geometric;
  std::uint64_t conflict_limit_ = 0;
  std::uint64_t propagation_limit_ = 0;
  std::atomic<bool> interrupted_{false};

  std::vector<Clause> clauses_;
  std::vector<std::vector<int>> watches_;
  std::vector<std::int8_t> assignments_;
  std::vector<int> levels_;
  std::vector<int> reasons_;
  std::vector<int> trail_;
  std::vector<int> trail_limits_;
  std::size_t queue_head_ = 0;
  std::vector<int> seen_;
  std::vector<double> variable_activity_;
  std::vector<std::uint64_t> variable_version_;
  std::vector<std::int8_t> saved_phase_;
  std::vector<VariableScope> variable_scope_;
  std::vector<int> model_;
  std::vector<std::vector<int>> proof_learned_;

  // The queue is defined out-of-line because HeapEntry is private.
  std::vector<HeapEntry> heap_storage_;
  Stats stats_;
  double variable_increment_ = 1.0;
  std::uint64_t learned_since_reduce_ = 0;
  std::uint64_t next_reduce_at_ = 2000;
  std::uint64_t restart_interval_ = 100;
  std::uint64_t restart_index_ = 1;
  std::uint64_t conflicts_since_restart_ = 0;
  std::uint64_t reduce_round_ = 0;
  int last_result_ = static_cast<int>(Result::Unknown);
};

} // namespace synsat

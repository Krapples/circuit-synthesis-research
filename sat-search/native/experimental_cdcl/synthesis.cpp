#include "synthesis.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <random>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace synsat {
namespace {

struct PairSelector {
  int first = -1;
  int second = -1;
  int variable = 0;
};

bool op_value(int op, bool a, bool b) {
  switch (op) {
    case 0: return a && b;
    case 1: return a && !b;
    case 2: return !a && b;
    case 3: return a || b;
    default: throw std::invalid_argument("invalid normal AIG operator");
  }
}

int gate_truth_table(int op) {
  int result = 0;
  for (int a = 0; a <= 1; ++a) {
    for (int b = 0; b <= 1; ++b) {
      const int assignment = a | (b << 1);
      if (op_value(op, a != 0, b != 0)) result |= 1 << assignment;
    }
  }
  return result;
}

void validate_tables(int n, const std::vector<std::uint8_t>& truth,
                     const std::vector<std::uint8_t>& care) {
  if (n < 0 || n > 16) {
    throw std::invalid_argument("the exact AIG frontend supports 0 <= n <= 16");
  }
  const std::size_t rows = std::size_t{1} << n;
  if (truth.size() != rows || care.size() != rows) {
    throw std::invalid_argument("truth and care vectors must each have 2^n entries");
  }
  for (std::size_t row = 0; row < rows; ++row) {
    if (truth[row] > 1 || care[row] > 1) {
      throw std::invalid_argument("truth and care entries must be Boolean");
    }
  }
}

class SsvAigEncoding {
public:
  SsvAigEncoding(int n, int budget, const std::vector<std::uint8_t>& truth,
                 const std::vector<std::uint8_t>& care, const AigOptions& options)
      : n_(n), budget_(budget), truth_(truth), care_(care), options_(options), rng_(options.seed) {
    if (budget_ <= 0) throw std::invalid_argument("positive gate budget required");
    solver_.set_reduce_policy(options_.reduce_policy);
    solver_.set_reduce_interval(options_.reduce_interval);
    solver_.set_restart_policy(options_.restart_policy);
    solver_.set_proof_enabled(options_.produce_proof);
    inverter_ = new_variable({VarRole::Auxiliary, -1, -1});
    create_structural_variables();
    add_minimum_search_constraints();
  }

  AigBudgetResult run() {
    AigBudgetResult result;
    result.budget = budget_;

    std::vector<int> cared_rows;
    cared_rows.reserve(care_.size());
    for (int row = 0; row < static_cast<int>(care_.size()); ++row) {
      if (care_[static_cast<std::size_t>(row)]) cared_rows.push_back(row);
    }

    if (options_.cegar &&
        options_.cegar_row_policy == CegarRowPolicy::SeededRandom) {
      std::shuffle(cared_rows.begin(), cared_rows.end(), rng_);
    }
    const int requested_initial_rows =
        options_.cegar_row_policy == CegarRowPolicy::FirstCounterexample
            ? 1
            : options_.initial_rows;
    const int initial_count = options_.cegar
        ? std::max(0, std::min(requested_initial_rows,
                               static_cast<int>(cared_rows.size())))
        : static_cast<int>(cared_rows.size());
    for (int index = 0; index < initial_count; ++index) {
      add_row(cared_rows[static_cast<std::size_t>(index)]);
    }

    while (true) {
      const Result solve_result = solver_.solve();
      if (solve_result == Result::Unknown) {
        result.status = AigStatus::Unknown;
        break;
      }
      if (solve_result == Result::Unsat) {
        result.status = AigStatus::Unsat;
        break;
      }

      decode_model(result.gates, result.output_node, result.output_inverted);
      if (satisfies_aig(n_, truth_, care_, result.gates, result.output_node,
                        result.output_inverted)) {
        result.status = AigStatus::Sat;
        break;
      }

      std::vector<int> counterexamples;
      const std::vector<std::uint8_t> output =
          evaluate_aig(n_, result.gates, result.output_node,
                       result.output_inverted);
      for (int row = 0; row < static_cast<int>(care_.size()); ++row) {
        const std::size_t index = static_cast<std::size_t>(row);
        if (care_[index] && output[index] != truth_[index]) {
          counterexamples.push_back(row);
        }
      }
      if (counterexamples.empty()) {
        throw std::logic_error("circuit checker and counterexample scan disagree");
      }
      int counterexample = counterexamples.front();
      if (options_.cegar_row_policy == CegarRowPolicy::SeededRandom) {
        std::uniform_int_distribution<std::size_t> choose(0, counterexamples.size() - 1);
        counterexample = counterexamples[choose(rng_)];
      }
      if (row_set_.count(counterexample)) {
        throw std::logic_error("CEGAR produced a counterexample row already in the encoding");
      }
      add_row(counterexample);
    }

    result.rows_added = static_cast<int>(row_set_.size());
    result.variables = solver_.variable_count();
    result.clauses = static_cast<int>(clauses_.size());
    result.stats = solver_.stats();
    if (options_.produce_proof) {
      result.cnf = std::move(clauses_);
      result.drup = solver_.drup_proof();
    }
    return result;
  }

private:
  int new_variable(VariableScope scope) {
    const int variable = ++next_variable_;
    solver_.set_variable_scope(variable, scope);
    return variable;
  }

  void add_clause(std::vector<int> clause) {
    clauses_.push_back(clause);
    solver_.add_clause(clause);
  }

  std::vector<int> add_exactly_one(const std::vector<int>& variables, int gate) {
    add_clause(variables);
    if (variables.size() <= 1) return {};
    std::vector<int> prefix;
    prefix.reserve(variables.size() - 1);
    for (std::size_t index = 0; index + 1 < variables.size(); ++index) {
      prefix.push_back(new_variable(
          {VarRole::Auxiliary, gate, -1}));
    }
    add_clause({-variables[0], prefix[0]});
    for (std::size_t index = 1; index + 1 < variables.size(); ++index) {
      add_clause({-variables[index], prefix[index]});
      add_clause({-prefix[index - 1], prefix[index]});
      add_clause({-variables[index], -prefix[index - 1]});
    }
    add_clause({-variables.back(), -prefix.back()});
    return prefix;
  }

  void create_structural_variables() {
    pairs_.resize(static_cast<std::size_t>(budget_));
    operations_.resize(static_cast<std::size_t>(budget_));
    const int operation_variable_count = options_.truth_table_operators ? 3 : 4;
    std::vector<int> previous_pair_prefix;

    for (int gate = 0; gate < budget_; ++gate) {
      const int node = n_ + gate;
      auto& pairs = pairs_[static_cast<std::size_t>(gate)];
      for (int second = 0; second < node; ++second) {
        for (int first = 0; first < second; ++first) {
          pairs.push_back({first, second,
                           new_variable({VarRole::FaninSelector, gate, -1})});
        }
      }
      std::vector<int> pair_variables;
      pair_variables.reserve(pairs.size());
      for (const PairSelector& pair : pairs) pair_variables.push_back(pair.variable);
      auto prefix = add_exactly_one(pair_variables, gate);
      if (options_.colex_fanins && options_.prefix_colex) {
        // With exactly one selector, prefix[i] iff the selected rank is <= i.
        // Each gate appends new pairs to the same colex enumeration. Enforce
        // previous rank <= current rank at all nontrivial previous thresholds.
        for (std::size_t i = 0; i < previous_pair_prefix.size(); ++i) {
          add_clause({-prefix[i], previous_pair_prefix[i]});
        }
        previous_pair_prefix = std::move(prefix);
      }

      auto& ops = operations_[static_cast<std::size_t>(gate)];
      for (int op = 0; op < operation_variable_count; ++op) {
        ops[static_cast<std::size_t>(op)] =
            new_variable({VarRole::GateOperation, gate, -1});
      }
      if (options_.truth_table_operators) {
        // The value on row 3 is true exactly when rows 1 and 2 agree.
        const int low = ops[0];
        const int high = ops[1];
        const int both = ops[2];
        add_clause({low, high, both});
        add_clause({-low, -high, both});
        add_clause({-low, high, -both});
        add_clause({low, -high, -both});
      } else {
        add_exactly_one(std::vector<int>(ops.begin(), ops.end()), gate);
      }
    }
  }

  void add_operator_order(int current_pair, int next_pair,
                          const std::array<int, 4>& current,
                          const std::array<int, 4>& next) {
    if (options_.truth_table_operators) {
      // The original operator indices are the two-bit numbers high:low.
      // The high bits cannot decrease. Unless they strictly increase, the
      // current low bit must be false and the next low bit must be true.
      add_clause({-current_pair, -next_pair, -current[1], next[1]});
      add_clause({-current_pair, -next_pair, -current[0], -current[1]});
      add_clause({-current_pair, -next_pair, -current[0], next[1]});
      add_clause({-current_pair, -next_pair, next[0], -current[1]});
      add_clause({-current_pair, -next_pair, next[0], next[1]});
      return;
    }
    for (std::size_t current_op = 0; current_op < current.size(); ++current_op) {
      for (std::size_t next_op = 0; next_op <= current_op; ++next_op) {
        add_clause({-current_pair, -next_pair, -current[current_op], -next[next_op]});
      }
    }
  }

  void add_minimum_search_constraints() {
    if (options_.all_steps_used) {
      for (int gate = 0; gate + 1 < budget_; ++gate) {
        const int node = n_ + gate;
        std::vector<int> readers;
        for (int later = gate + 1; later < budget_; ++later) {
          for (const PairSelector& pair : pairs_[static_cast<std::size_t>(later)]) {
            if (pair.first == node || pair.second == node) {
              readers.push_back(pair.variable);
            }
          }
        }
        add_clause(std::move(readers));
      }
    }

    for (int gate = 0; gate + 1 < budget_; ++gate) {
      const auto& current_pairs = pairs_[static_cast<std::size_t>(gate)];
      const auto& next_pairs = pairs_[static_cast<std::size_t>(gate + 1)];
      const auto& current_ops = operations_[static_cast<std::size_t>(gate)];
      const auto& next_ops = operations_[static_cast<std::size_t>(gate + 1)];

      for (std::size_t rank = 0; rank < current_pairs.size(); ++rank) {
        const int current = current_pairs[rank].variable;
        if (options_.colex_fanins && !options_.prefix_colex) {
          for (std::size_t lower = 0; lower < rank; ++lower) {
            add_clause({-current, -next_pairs[lower].variable});
          }
        }
        if (options_.operator_order) {
          add_operator_order(current, next_pairs[rank].variable, current_ops, next_ops);
        }
      }
    }

    if (options_.full_no_reapplication) {
      add_full_no_reapplication();
    } else if (options_.basic_no_reapplication) {
      add_basic_no_reapplication();
    }
  }

  void add_basic_no_reapplication() {
    // The adjacent-step absorption cases are exact-preserving: AND-after-AND
    // and OR-after-OR can be rewired to the earlier gate's other input.
    for (int gate = 0; gate + 1 < budget_; ++gate) {
      const int node = n_ + gate;
      const auto& current_pairs = pairs_[static_cast<std::size_t>(gate)];
      const auto& next_pairs = pairs_[static_cast<std::size_t>(gate + 1)];
      const auto& current_ops = operations_[static_cast<std::size_t>(gate)];
      const auto& next_ops = operations_[static_cast<std::size_t>(gate + 1)];
      for (const PairSelector& current : current_pairs) {
        for (int other : {current.first, current.second}) {
          const int lo = std::min(other, node);
          const int hi = std::max(other, node);
          for (const PairSelector& next : next_pairs) {
            if (next.first != lo || next.second != hi) continue;
            for (int op : {0, 3}) {
              if (options_.truth_table_operators) {
                // AND has low bits 00 and OR has low bits 11.
                const int sign = op == 0 ? 1 : -1;
                add_clause({-current.variable, -next.variable,
                            sign * current_ops[0], sign * current_ops[1],
                            sign * next_ops[0], sign * next_ops[1]});
              } else {
                add_clause({-current.variable, -next.variable,
                            -current_ops[static_cast<std::size_t>(op)],
                            -next_ops[static_cast<std::size_t>(op)]});
              }
            }
          }
        }
      }
    }
  }

  void add_full_no_reapplication() {
    // Minimum-preserving only: a later gate reading g and one of g's own
    // fanins can be rewired to the earlier fanins without increasing size.
    for (int gate = 0; gate < budget_; ++gate) {
      const int node = n_ + gate;
      const auto& current_pairs = pairs_[static_cast<std::size_t>(gate)];
      for (int later = gate + 1; later < budget_; ++later) {
        const auto& later_pairs = pairs_[static_cast<std::size_t>(later)];
        for (const PairSelector& current : current_pairs) {
          for (int other : {current.first, current.second}) {
            const int lo = std::min(other, node);
            const int hi = std::max(other, node);
            for (const PairSelector& next : later_pairs) {
              if (next.first == lo && next.second == hi) {
                add_clause({-current.variable, -next.variable});
              }
            }
          }
        }
      }
    }
  }

  bool op_value(int op, bool a, bool b) const {
    return synsat::op_value(op, a, b);
  }

  void add_row(int row) {
    if (!row_set_.insert(row).second) return;
    std::vector<int> values(static_cast<std::size_t>(budget_));
    for (int gate = 0; gate < budget_; ++gate) {
      values[static_cast<std::size_t>(gate)] =
          new_variable({VarRole::TruthValue, gate, row});
    }

    for (int gate = 0; gate < budget_; ++gate) {
      const auto& pairs = pairs_[static_cast<std::size_t>(gate)];
      const auto& ops = operations_[static_cast<std::size_t>(gate)];
      const int output = values[static_cast<std::size_t>(gate)];
      for (const PairSelector& pair : pairs) {
        for (int a = 0; a <= 1; ++a) {
          for (int b = 0; b <= 1; ++b) {
            std::vector<int> condition{-pair.variable};
            bool possible = true;
            const std::array<std::pair<int, int>, 2> inputs{{
                {pair.first, a}, {pair.second, b}}};
            for (const auto& input : inputs) {
              const int node = input.first;
              const int wanted = input.second;
              if (node < n_) {
                const bool actual = ((row >> node) & 1) != 0;
                if (actual != (wanted != 0)) possible = false;
              } else {
                const int wire = values[static_cast<std::size_t>(node - n_)];
                condition.push_back(wanted ? -wire : wire);
              }
            }
            if (!possible) continue;

            if (a == 0 && b == 0) {
              std::vector<int> clause = condition;
              clause.push_back(-output);
              add_clause(std::move(clause));
              continue;
            }

            if (options_.truth_table_operators) {
              const int value = ops[static_cast<std::size_t>((a | (b << 1)) - 1)];
              condition.push_back(-value);
              condition.push_back(output);
              add_clause(condition);
              condition[condition.size() - 2] = value;
              condition.back() = -output;
              add_clause(std::move(condition));
              continue;
            }

            for (int op = 0; op < 4; ++op) {
              std::vector<int> clause = condition;
              clause.push_back(-ops[static_cast<std::size_t>(op)]);
              clause.push_back(op_value(op, a != 0, b != 0) ? output : -output);
              add_clause(std::move(clause));
            }
          }
        }
      }
    }

    // The output inverter is free. Encode output(row) XOR inverter = target(row).
    const int output = values.back();
    const int inverter = inverter_;
    const bool target = truth_[static_cast<std::size_t>(row)] != 0;
    if (target) {
      add_clause({output, inverter});
      add_clause({-output, -inverter});
    } else {
      add_clause({-output, inverter});
      add_clause({output, -inverter});
    }
    row_variables_[row] = std::move(values);
  }

  void decode_model(std::vector<AigGate>& gates, int& output_node,
                    bool& output_inverted) const {
    const std::vector<int>& model = solver_.model();
    auto is_true = [&model](int variable) {
      if (variable <= 0 || static_cast<std::size_t>(variable) > model.size()) {
        throw std::logic_error("model omits an SSV selector");
      }
      return model[static_cast<std::size_t>(variable - 1)] > 0;
    };

    gates.clear();
    gates.reserve(static_cast<std::size_t>(budget_));
    for (int gate = 0; gate < budget_; ++gate) {
      const PairSelector* selected_pair = nullptr;
      for (const PairSelector& pair : pairs_[static_cast<std::size_t>(gate)]) {
        if (is_true(pair.variable)) {
          if (selected_pair) throw std::logic_error("multiple fanin pairs selected");
          selected_pair = &pair;
        }
      }
      int selected_op = -1;
      const auto& ops = operations_[static_cast<std::size_t>(gate)];
      if (options_.truth_table_operators) {
        selected_op = static_cast<int>(is_true(ops[0])) +
                      2 * static_cast<int>(is_true(ops[1]));
      } else {
        for (int op = 0; op < 4; ++op) {
          if (is_true(ops[static_cast<std::size_t>(op)])) {
            if (selected_op >= 0) throw std::logic_error("multiple operators selected");
            selected_op = op;
          }
        }
      }
      if (!selected_pair || selected_op < 0) {
        throw std::logic_error("model violates the exactly-one SSV constraints");
      }
      gates.push_back({gate_truth_table(selected_op), selected_pair->first,
                       selected_pair->second});
    }
    output_node = n_ + budget_ - 1;
    output_inverted = is_true(inverter_);
  }

  int n_;
  int budget_;
  const std::vector<std::uint8_t>& truth_;
  const std::vector<std::uint8_t>& care_;
  const AigOptions& options_;
  std::mt19937_64 rng_;
  Solver solver_;
  int next_variable_ = 0;
  int inverter_ = 0;
  std::vector<std::vector<PairSelector>> pairs_;
  // One-hot selectors, or three truth bits in row order (last slot unused).
  std::vector<std::array<int, 4>> operations_;
  std::unordered_set<int> row_set_;
  std::unordered_map<int, std::vector<int>> row_variables_;
  std::vector<std::vector<int>> clauses_;
};

bool matches_zero_gate(int n, const std::vector<std::uint8_t>& truth,
                       const std::vector<std::uint8_t>& care,
                       bool constant, int constant_value, int node, bool inv) {
  for (std::size_t row = 0; row < care.size(); ++row) {
    if (!care[row]) continue;
    bool output = constant ? (constant_value != 0)
                           : (((row >> node) & 1U) != 0) != inv;
    if (output != (truth[row] != 0)) return false;
  }
  (void)n;
  return true;
}

AigBudgetResult solve_budget_internal(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int budget,
    const AigOptions& options) {
  validate_tables(n, truth, care);
  if (budget <= 0) {
    throw std::invalid_argument("positive gate budget required; zero-gate functions are handled by minimum_aig");
  }
  SsvAigEncoding encoding(n, budget, truth, care, options);
  return encoding.run();
}

} // namespace

AigBudgetResult solve_aig_minimum_budget(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int budget,
    const AigOptions& options) {
  if (options.full_no_reapplication) {
    throw std::invalid_argument(
        "full no-reapplication is valid only in increasing minimum_aig search");
  }
  return solve_budget_internal(n, truth, care, budget, options);
}

AigMinimumResult minimum_aig(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int start, int max_budget,
    const AigOptions& options, const AigBudgetCallback& on_budget) {
  validate_tables(n, truth, care);

  AigMinimumResult result;
  for (int value = 0; value <= 1; ++value) {
    if (matches_zero_gate(n, truth, care, true, value, -1, false)) {
      result.status = AigStatus::Sat;
      result.steps = 0;
      result.output_is_constant = true;
      result.constant_value = value;
      return result;
    }
  }
  for (int node = 0; node < n; ++node) {
    for (int inv = 0; inv <= 1; ++inv) {
      if (matches_zero_gate(n, truth, care, false, 0, node, inv != 0)) {
        result.status = AigStatus::Sat;
        result.steps = 0;
        result.output_node = node;
        result.output_inverted = inv != 0;
        return result;
      }
    }
  }

  const int first = std::max(1, start);
  if (first > max_budget) {
    result.status = AigStatus::Unknown;
    return result;
  }
  for (int budget = first; budget <= max_budget; ++budget) {
    const auto begin = std::chrono::steady_clock::now();
    AigBudgetResult current = solve_budget_internal(n, truth, care, budget, options);
    const double seconds = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - begin).count();
    result.budgets.push_back({current.status, current.budget,
                              current.rows_added, current.variables,
                              current.clauses, seconds, current.stats});
    if (on_budget) on_budget(current, seconds);
    if (current.status == AigStatus::Sat) {
      result.status = AigStatus::Sat;
      result.steps = budget;
      result.output_node = current.output_node;
      result.output_inverted = current.output_inverted;
      result.gates = std::move(current.gates);
      return result;
    }
    if (current.status == AigStatus::Unknown) {
      result.status = AigStatus::Unknown;
      return result;
    }
  }
  result.status = result.budgets.empty() ? AigStatus::Unknown : AigStatus::Unsat;
  return result;
}

std::vector<std::uint8_t> evaluate_aig(
    int n, const std::vector<AigGate>& gates, int output_node,
    bool output_inverted) {
  if (n < 0 || n > 16) throw std::invalid_argument("invalid input count");
  const std::size_t rows = std::size_t{1} << n;
  std::vector<std::uint8_t> output(rows, 0);
  for (std::size_t row = 0; row < rows; ++row) {
    std::vector<std::uint8_t> values(static_cast<std::size_t>(n) + gates.size(), 0);
    for (int input = 0; input < n; ++input) {
      values[static_cast<std::size_t>(input)] =
          static_cast<std::uint8_t>((row >> input) & 1U);
    }
    for (std::size_t index = 0; index < gates.size(); ++index) {
      const AigGate& gate = gates[index];
      const int node = n + static_cast<int>(index);
      if (gate.fanin0 < 0 || gate.fanin1 < 0 ||
          gate.fanin0 >= node || gate.fanin1 >= node ||
          gate.truth_table < 0 || gate.truth_table > 15) {
        throw std::invalid_argument("malformed AIG gate");
      }
      const bool a = values[static_cast<std::size_t>(gate.fanin0)] != 0;
      const bool b = values[static_cast<std::size_t>(gate.fanin1)] != 0;
      const int assignment = static_cast<int>(a) | (static_cast<int>(b) << 1);
      values[static_cast<std::size_t>(node)] =
          static_cast<std::uint8_t>((gate.truth_table >> assignment) & 1);
    }
    if (output_node < 0 ||
        static_cast<std::size_t>(output_node) >= values.size()) {
      throw std::invalid_argument("output node is outside the circuit");
    }
    output[row] = static_cast<std::uint8_t>(
        (values[static_cast<std::size_t>(output_node)] != 0) != output_inverted);
  }
  return output;
}

bool satisfies_aig(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, const std::vector<AigGate>& gates,
    int output_node, bool output_inverted) {
  validate_tables(n, truth, care);
  const std::vector<std::uint8_t> output =
      evaluate_aig(n, gates, output_node, output_inverted);
  for (std::size_t row = 0; row < care.size(); ++row) {
    if (care[row] && output[row] != truth[row]) return false;
  }
  return true;
}

const char* aig_status_name(AigStatus status) {
  switch (status) {
    case AigStatus::Sat: return "SAT";
    case AigStatus::Unsat: return "UNSAT";
    case AigStatus::Unknown: return "UNKNOWN";
  }
  return "UNKNOWN";
}

} // namespace synsat

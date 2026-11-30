#include "synsat.hpp"

#include <algorithm>
#include <cstdlib>
#include <random>
#include <stdexcept>
#include <vector>

using synsat::InitialPolarity;
using synsat::InitialVariableOrder;
using synsat::Result;
using synsat::Solver;

static void require(bool condition, const char* message) {
  if (!condition) throw std::runtime_error(message);
}

static bool same_set(std::vector<int> left, std::vector<int> right) {
  std::sort(left.begin(), left.end());
  std::sort(right.begin(), right.end());
  return left == right;
}

int main() {
  {
    Solver solver;
    solver.add_clause({1, 2});
    require(solver.solve({-1, -2}) == Result::Unsat,
            "opposite assumptions should be UNSAT");
    const auto core = solver.assumption_core();
    require(same_set(core, {-1, -2}), "two-literal assumption core is incomplete");
    Solver check;
    check.add_clause({1, 2});
    require(check.solve(core) == Result::Unsat,
            "reported assumption core is not itself UNSAT");
  }
  {
    Solver solver;
    solver.add_clause({1});
    require(solver.solve({-1}) == Result::Unsat,
            "root implication should conflict with assumption");
    require(same_set(solver.assumption_core(), {-1}),
            "root-conflict core should contain the conflicting assumption");
  }
  {
    Solver solver;
    solver.add_clause({-1, 2});
    solver.add_clause({-2});
    require(solver.solve({1}) == Result::Unsat,
            "propagated assumption conflict should be UNSAT");
    require(same_set(solver.assumption_core(), {1}),
            "propagation conflict core should retain its assumption");
  }
  {
    Solver solver;
    solver.add_native_at_most_one({1, 2, 3});
    require(solver.solve({1, 2}) == Result::Unsat,
            "two positive at-most-one assumptions should conflict");
    const auto core = solver.assumption_core();
    require(same_set(core, {1, 2}),
            "native-cardinality conflict core should retain both assumptions");
    Solver check;
    check.add_native_at_most_one({1, 2, 3});
    require(check.solve(core) == Result::Unsat,
            "reported native-cardinality core is not itself UNSAT");
  }
  {
    Solver positive;
    positive.set_initial_variable_order(InitialVariableOrder::ReverseCreation);
    positive.set_initial_polarity(InitialPolarity::Positive);
    require(positive.solve() == Result::Sat, "empty formula should be SAT");
    require(positive.model().size() == 0,
            "variables absent from formula should not be invented");

    positive.add_clause({1, 2});
    require(positive.solve() == Result::Sat, "positive phase formula should be SAT");
    require(positive.model()[0] > 0 && positive.model()[1] > 0,
            "positive initial polarity was not honored");

    Solver negative;
    negative.set_initial_variable_order(InitialVariableOrder::RolePriority);
    negative.set_initial_polarity(InitialPolarity::Negative);
    negative.add_clause({-1, -2});
    require(negative.solve() == Result::Sat, "negative phase formula should be SAT");
    require(negative.model()[0] < 0 && negative.model()[1] < 0,
            "negative initial polarity was not honored");
  }
  {
    Solver native;
    native.add_native_at_most_one({1, 2, 3});
    native.add_clause({1});
    require(native.solve() == Result::Sat,
            "native at-most-one propagation should preserve satisfiability");
    require(native.model()[0] > 0 && native.model()[1] < 0 && native.model()[2] < 0,
            "native at-most-one failed to propagate other selectors false");
    require(native.stats().native_cardinality_propagations == 2,
            "native at-most-one propagation count is wrong");
    native.add_clause({2});
    require(native.solve() == Result::Unsat,
            "native at-most-one should reject two selected variables");
  }
  {
    std::mt19937 random(0x5a17u);
    for (int trial = 0; trial < 24; ++trial) {
      Solver native;
      Solver cnf;
      native.add_native_at_most_one({1, 2, 3, 4});
      for (int left = 1; left <= 4; ++left)
        for (int right = left + 1; right <= 4; ++right)
          cnf.add_clause({-left, -right});
      std::vector<std::vector<int>> formula;
      const int clauses = 2 + static_cast<int>(random() % 10);
      for (int ci = 0; ci < clauses; ++ci) {
        std::vector<int> clause;
        std::vector<int> vars{1, 2, 3, 4};
        std::shuffle(vars.begin(), vars.end(), random);
        const int width = 1 + static_cast<int>(random() % 3);
        for (int i = 0; i < width; ++i)
          clause.push_back((random() & 1u) ? vars[i] : -vars[i]);
        formula.push_back(clause);
        native.add_clause(clause);
        cnf.add_clause(clause);
      }
      for (int code = 0; code < 81; ++code) {
        int digits = code;
        std::vector<int> assumptions;
        for (int variable = 1; variable <= 4; ++variable) {
          const int digit = digits % 3;
          digits /= 3;
          if (digit == 1) assumptions.push_back(variable);
          else if (digit == 2) assumptions.push_back(-variable);
        }
        const Result native_result = native.solve(assumptions);
        const Result cnf_result = cnf.solve(assumptions);
        require(native_result == cnf_result,
                "native at-most-one disagrees with pairwise CNF under assumptions");
        if (native_result == Result::Sat) {
          const auto& model = native.model();
          int true_count = 0;
          for (int variable = 1; variable <= 4; ++variable)
            true_count += model[static_cast<std::size_t>(variable - 1)] > 0;
          require(true_count <= 1, "native cardinality model violates at-most-one");
          for (const auto& clause : formula) {
            bool satisfied = false;
            for (int literal : clause)
              satisfied |= (model[static_cast<std::size_t>(std::abs(literal) - 1)] > 0) ==
                           (literal > 0);
            require(satisfied, "native cardinality model violates a base clause");
          }
        }
      }
    }
  }
}

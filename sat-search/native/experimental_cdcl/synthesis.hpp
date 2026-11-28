#pragma once

#include "synsat.hpp"

#include <cstdint>
#include <functional>
#include <string>
#include <vector>

namespace synsat {

enum class AigStatus { Sat, Unsat, Unknown };
enum class CegarRowPolicy { SeededRandom = 0, FirstCounterexample = 1 };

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
  CegarRowPolicy cegar_row_policy = CegarRowPolicy::SeededRandom;

  // These are minimum-search constraints. The public API searches increasing
  // budgets from a caller-supplied proved lower bound; it is not an exact-size
  // arbitrary-prefix synthesis API.
  bool all_steps_used = true;
  bool colex_fanins = true;
  bool operator_order = true;
  bool basic_no_reapplication = true;
  bool full_no_reapplication = false;

  bool produce_proof = false;
  ReducePolicy reduce_policy = ReducePolicy::Lbd;
  std::uint64_t reduce_interval = 2000;
  RestartPolicy restart_policy = RestartPolicy::Geometric;
  // Encode operators by their three nonzero-row truth-table positions.
  bool truth_table_operators = false;
  // Reuse the sequential fanin selector prefixes to encode colex order.
  bool prefix_colex = false;
};

struct AigBudgetResult {
  AigStatus status = AigStatus::Unknown;
  int budget = -1;
  int rows_added = 0;
  int variables = 0;
  int clauses = 0;
  Stats stats;
  std::vector<AigGate> gates;
  int output_node = -1;
  bool output_inverted = false;
  std::vector<std::vector<int>> cnf;
  std::string drup;
};

struct AigBudgetSummary {
  AigStatus status = AigStatus::Unknown;
  int budget = -1;
  int rows_added = 0;
  int variables = 0;
  int clauses = 0;
  double seconds = 0.0;
  Stats stats;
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

std::vector<std::uint8_t> evaluate_aig(
    int n, const std::vector<AigGate>& gates, int output_node,
    bool output_inverted);

bool satisfies_aig(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, const std::vector<AigGate>& gates,
    int output_node, bool output_inverted);

const char* aig_status_name(AigStatus status);

} // namespace synsat

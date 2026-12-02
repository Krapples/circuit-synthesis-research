#include "synthesis.hpp"
#include "complexity_bounds.hpp"
#include "constructive.hpp"
#include "cube_certificate.hpp"
#include "drup_check.hpp"
#include "lrup_check.hpp"
#include "math_certificate.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <exception>
#include <limits>
#include <memory>
#include <mutex>
#include <random>
#include <sstream>
#include <stdexcept>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace synsat {
namespace {

// The option part of the symvar / signed-symmetry proof scope (AUDIT_20261129.md,
// "Symmetric-input order"): native operator order, the default breaks, and none
// of the opt-in pruning rules the proof does not cover. Not the monotone basis.
bool symmetry_options_proved_compatible(const AigOptions& options) {
  return !options.monotone && options.operator_order_policy == OperatorOrderPolicy::Native &&
         !options.full_no_reapplication && !options.prune_output_canalization &&
         !options.cofactor_reader_caps && !options.residual_frontier &&
         !options.recursive_gate_elimination && !options.single_reader_constraints &&
         !options.essential_input_coverage && !options.signed_path_constraints;
}

// --symvar / --symgroup force the symmetry orders on even outside that scope.
// That is a research knob for solver verdicts; a certificate would then rest on
// an unproved combination, so proof mode refuses it.
void require_certified_symmetry_scope(const AigOptions& options) {
  if (!options.produce_proof) return;
  if ((options.symmetric_input_order == 1 || options.signed_symmetry_order == 1) &&
      !symmetry_options_proved_compatible(options))
    throw std::invalid_argument(
        "proofs with --symvar/--symgroup need the symvar proof scope: native operator "
        "order, no monotone basis and no opt-in pruning rule outside that proof");
}

struct PairSelector {
  int first = -1;
  int second = -1;
  int variable = 0;
  int rank = -1;
};

bool visit_fence_prefixes(int remaining, std::vector<int>& prefix,
                          const std::function<bool(const std::vector<int>&)>& visit,
                          bool filter_impossible_fences) {
  if (remaining == 0) {
    // Every gate in a minimum circuit is in the output cone. Gates in the
    // level immediately below the unique root must therefore feed the root
    // directly, so that level can contain at most two gates.
    if (filter_impossible_fences) {
      int above = 1; // unique root
      for (auto it = prefix.rbegin(); it != prefix.rend(); ++it) {
        if (*it > above + 1) return true;
        above += *it;
      }
    }
    prefix.push_back(1);
    const bool keep_going = visit(prefix);
    prefix.pop_back();
    return keep_going;
  }
  for (int first_level_size = remaining; first_level_size >= 1;
       --first_level_size) {
    prefix.push_back(first_level_size);
    const bool keep_going =
        visit_fence_prefixes(remaining - first_level_size, prefix, visit,
                             filter_impossible_fences);
    prefix.pop_back();
    if (!keep_going) return false;
  }
  return true;
}

void visit_topology_fences(
    int budget,
    const std::function<bool(const std::vector<int>&)>& visit,
    bool filter_impossible_fences) {
  if (budget == 1) {
    visit(std::vector<int>{1});
    return;
  }
  std::vector<int> prefix;
  visit_fence_prefixes(budget - 1, prefix, visit, filter_impossible_fences);
}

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

// Signed input symmetry tau: tau(x)_i = x_{map[i]} xor bit i of negate. It is a
// symmetry of the specification when every cared row x maps to a cared row
// tau(x) with the same target value. If C agrees with the specification, so
// does C' = C o tau, which reads input map[i] wherever C read input i.
struct InputSymmetry {
  std::vector<int> map;
  std::uint32_t negate = 0;
};

std::size_t apply_symmetry(const InputSymmetry& symmetry, std::size_t row) {
  std::size_t out = 0;
  for (std::size_t i = 0; i < symmetry.map.size(); ++i)
    out |= (((row >> symmetry.map[i]) ^ (symmetry.negate >> i)) & 1U) << i;
  return out;
}

bool preserves_specification(const InputSymmetry& symmetry,
                             const std::vector<std::uint8_t>& truth,
                             const std::vector<std::uint8_t>& care,
                             const std::vector<std::size_t>& cared_rows) {
  for (std::size_t row : cared_rows) {
    const std::size_t image = apply_symmetry(symmetry, row);
    if (!care[image] || truth[image] != truth[row]) return false;
  }
  return true;
}

int symmetry_support_size(const InputSymmetry& symmetry) {
  int size = 0;
  for (std::size_t i = 0; i < symmetry.map.size(); ++i)
    if (symmetry.map[i] != static_cast<int>(i) || ((symmetry.negate >> i) & 1U)) ++size;
  return size;
}

// Non-identity input symmetries of the specification, smallest support first.
// n <= 6: every signed permutation is tested (permutations with a non-identity
// map only; a pure negation never changes a fanin pair). n > 6: unsigned
// permutations by backtracking with per-input signature pruning and a node cap.
// Any subset of the true symmetries is a sound input to the ordering constraints.
std::vector<InputSymmetry> find_input_symmetries_uncached(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, std::size_t limit) {
  std::vector<std::size_t> cared_rows;
  for (std::size_t row = 0; row < care.size(); ++row)
    if (care[row]) cared_rows.push_back(row);
  std::vector<InputSymmetry> found;
  if (n <= 1 || cared_rows.empty()) return found;
  if (n > 6 && cared_rows.size() > 4096) return found;  // keep the search cheap
  if (n <= 6) {
    InputSymmetry symmetry;
    symmetry.map.resize(static_cast<std::size_t>(n));
    for (int i = 0; i < n; ++i) symmetry.map[static_cast<std::size_t>(i)] = i;
    while (std::next_permutation(symmetry.map.begin(), symmetry.map.end())) {
      for (std::uint32_t negate = 0; negate < (1U << n); ++negate) {
        symmetry.negate = negate;
        if (preserves_specification(symmetry, truth, care, cared_rows))
          found.push_back(symmetry);
      }
    }
  } else {
    // A symmetry is a bijection on cared rows, so input i and map[i] are set
    // in equally many cared rows, and in equally many cared one-rows.
    std::vector<std::pair<int, int>> signature(static_cast<std::size_t>(n));
    for (std::size_t row : cared_rows)
      for (int i = 0; i < n; ++i)
        if ((row >> i) & 1U) {
          ++signature[static_cast<std::size_t>(i)].first;
          signature[static_cast<std::size_t>(i)].second += truth[row];
        }
    std::vector<std::vector<std::size_t>> rows_with(static_cast<std::size_t>(n));
    for (std::size_t row : cared_rows)
      for (int i = 0; i < n; ++i)
        if ((row >> i) & 1U) rows_with[static_cast<std::size_t>(i)].push_back(row);
    std::vector<int> map(static_cast<std::size_t>(n), -1), inverse(static_cast<std::size_t>(n), -1);
    std::size_t image_mask = 0, nodes = 0;
    const std::size_t node_cap = 2000000, collect_cap = std::max<std::size_t>(limit, 1) * 8;
    // Row x is checkable once all inputs set in x are in the image; then
    // tau(x) sets exactly the inputs i with map[i] set in x.
    const auto rows_ok = [&](int value) {
      for (std::size_t row : rows_with[static_cast<std::size_t>(value)]) {
        if ((row & ~image_mask) != 0) continue;
        std::size_t image = 0;
        for (std::size_t bits = row; bits; bits &= bits - 1) {
          int bit = 0;
          while (((bits >> bit) & 1U) == 0) ++bit;
          image |= std::size_t{1} << inverse[static_cast<std::size_t>(bit)];
        }
        if (!care[image] || truth[image] != truth[row]) return false;
      }
      return true;
    };
    std::function<void(int)> extend = [&](int i) {
      if (++nodes > node_cap || found.size() >= collect_cap) return;
      if (i == n) {
        bool identity = true;
        for (int k = 0; k < n; ++k) identity = identity && map[static_cast<std::size_t>(k)] == k;
        if (!identity) {
          InputSymmetry symmetry{map, 0};
          if (preserves_specification(symmetry, truth, care, cared_rows))
            found.push_back(std::move(symmetry));
        }
        return;
      }
      for (int value = 0; value < n; ++value) {
        if ((image_mask >> value) & 1U) continue;
        if (signature[static_cast<std::size_t>(value)] != signature[static_cast<std::size_t>(i)]) continue;
        map[static_cast<std::size_t>(i)] = value;
        inverse[static_cast<std::size_t>(value)] = i;
        image_mask |= std::size_t{1} << value;
        if (rows_ok(value)) extend(i + 1);
        image_mask &= ~(std::size_t{1} << value);
        inverse[static_cast<std::size_t>(value)] = -1;
        map[static_cast<std::size_t>(i)] = -1;
      }
    };
    extend(0);
  }
  std::stable_sort(found.begin(), found.end(),
                   [](const InputSymmetry& a, const InputSymmetry& b) {
                     return symmetry_support_size(a) < symmetry_support_size(b);
                   });
  if (found.size() > limit) found.resize(limit);
  return found;
}

// Encodings are built per budget and per cube thread; the search runs once
// per specification.
std::shared_ptr<const std::vector<InputSymmetry>> find_input_symmetries(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, std::size_t limit) {
  static std::mutex mutex;
  static std::vector<std::pair<std::vector<std::uint8_t>,
                               std::shared_ptr<const std::vector<InputSymmetry>>>> cache;
  std::vector<std::uint8_t> key;
  key.reserve(2 * truth.size() + 9);
  key.push_back(static_cast<std::uint8_t>(n));
  for (int shift = 0; shift < 64; shift += 8)
    key.push_back(static_cast<std::uint8_t>(limit >> shift));
  key.insert(key.end(), truth.begin(), truth.end());
  key.insert(key.end(), care.begin(), care.end());
  std::lock_guard<std::mutex> lock(mutex);
  for (const auto& entry : cache)
    if (entry.first == key) return entry.second;
  if (cache.size() >= 16) cache.erase(cache.begin());
  cache.emplace_back(std::move(key), std::make_shared<const std::vector<InputSymmetry>>(
                                         find_input_symmetries_uncached(n, truth, care, limit)));
  return cache.back().second;
}

struct CubeCertificatePart {
  std::vector<std::vector<int>> cnf;
  std::vector<DrupStep> proof;
  std::vector<int> rows;
  std::vector<std::size_t> clause_ends;
  std::vector<int> variable_ends;
  int base_clauses = 0;
  int base_variables = 0;
};

class SsvAigEncoding {
public:
  SsvAigEncoding(int n, int budget, const std::vector<std::uint8_t>& truth,
                 const std::vector<std::uint8_t>& care, const AigOptions& options,
                 const std::vector<int>& topology_fence)
      : n_(n), budget_(budget), truth_(truth), care_(care), options_(options),
        topology_fence_(topology_fence), rng_(options.seed) {
    if (budget_ <= 0) throw std::invalid_argument("positive gate budget required");
    if (options_.signed_reconvergence_no_reapplication && has_topology_fence())
      throw std::invalid_argument(
          "signed reconvergence no-reapplication is incompatible with topology-fence search");
    if (options_.first_gate_bounds &&
        (n_ > 6 || !options_.all_steps_used || options_.produce_proof || options_.monotone))
      throw std::invalid_argument(
          "first-gate bounds require a live-gate free-complement search with at most six inputs; "
          "portable proof export for its selector exclusions is still unavailable");
    initialize_topology_fence();
    solver_.set_reduce_policy(options_.reduce_policy);
    solver_.set_reduce_interval(options_.reduce_interval);
    solver_.set_reduce_increment(options_.reduce_increment);
    solver_.set_restart_policy(options_.restart_policy);
    solver_.set_synthesis_branching(options_.synthesis_branching);
    solver_.set_clause_subsumption(options_.clause_subsumption);
    solver_.set_binary_implication_simplification(options_.binary_implication_simplification);
    solver_.set_blocking_literals(options_.blocking_literals);
    solver_.set_clause_minimization(options_.clause_minimization);
    if (options_.lrup_proof) solver_.enable_lrup();
    else solver_.set_proof_enabled(options_.produce_proof);
    solver_.set_proof_timing(options_.proof_timing);
    solver_.set_initial_variable_order(options_.initial_variable_order);
    solver_.set_initial_polarity(options_.initial_polarity);
    if (!options_.cegar && !options_.cegar_replay_rows.empty())
      throw std::invalid_argument("CEGAR row replay requires CEGAR to be enabled");
    if (!care_.empty() && care_[0]) {
      fixed_output_phase_ = truth_[0] != 0;
    } else {
      inverter_ = new_variable({VarRole::Auxiliary, -1, -1});
      if (options_.monotone) add_clause({-inverter_});
    }
    create_structural_variables();
    if (options_.first_gate_bounds) exclude_first_gate_choices();
    preallocate_simulation_variables();
    add_minimum_search_constraints();
    flush_clauses();
    base_clause_count_ = static_cast<int>(clauses_.size());
    base_variable_count_ = solver_.variable_count();
  }

  // Thread-safe and sticky: the solver never clears the flag itself, so an
  // interrupt sent before or during run() makes it return UNKNOWN.
  void interrupt() { solver_.interrupt(); }
  int first_gate_choices_excluded() const { return first_gate_choices_excluded_; }
  double first_gate_bounds_seconds() const { return first_gate_bounds_seconds_; }

  // Cube split on the last gate's fanin pair. The gate's at-least-one clause
  // over these selectors makes the cubes exhaustive, so the budget is UNSAT
  // iff every cube is UNSAT. The cube is a solver assumption; the CNF is unchanged.
  // With depth d the cubes are the product of the fanin-pair selectors of the
  // last d gates; each gate's at-least-one clause keeps the product exhaustive.
  // Exact product, saturating at limit + 1 (callers must never truncate the
  // cube range: a skipped cube would make an UNSAT verdict unsound).
  long long cube_count(int depth, long long limit) const {
    long long count = 1;
    for (int gate = budget_ - 1; gate >= std::max(0, budget_ - depth); --gate) {
      count *= static_cast<long long>(pairs_[static_cast<std::size_t>(gate)].size());
      if (count > limit) return limit + 1;
    }
    return count;
  }
  void restrict_to_cube(int depth, int index) {
    assumptions_.clear();
    for (int gate = budget_ - 1; gate >= std::max(0, budget_ - depth); --gate) {
      const auto& pairs = pairs_[static_cast<std::size_t>(gate)];
      const int size = static_cast<int>(pairs.size());
      assumptions_.push_back(pairs[static_cast<std::size_t>(index % size)].variable);
      index /= size;
    }
  }

  // The selector variables of the last d gates, last gate first, in the digit
  // order restrict_to_cube uses.
  std::vector<std::vector<int>> cube_selectors(int depth) const {
    std::vector<std::vector<int>> selectors;
    for (int gate = budget_ - 1; gate >= std::max(0, budget_ - depth); --gate) {
      selectors.emplace_back();
      for (const auto& pair : pairs_[static_cast<std::size_t>(gate)])
        selectors.back().push_back(pair.variable);
    }
    return selectors;
  }

  // Keep the clauses across run() calls (the cube split reuses one encoding)
  // and hand them over once with take_certificate().
  void defer_certificate() { defer_certificate_ = true; }
  CubeCertificatePart take_certificate() {
    return {std::move(clauses_), std::move(solver_).take_drup_steps(),
            std::move(row_order_), std::move(cegar_clause_offsets_),
            std::move(cegar_round_variables_), base_clause_count_, base_variable_count_};
  }
  CubeLrupPart take_lrup_certificate(std::vector<std::size_t> cubes) {
    return {std::move(clauses_), std::move(solver_).take_lrup_steps(), std::move(cubes)};
  }
  std::size_t base_clause_count() const { return static_cast<std::size_t>(base_clause_count_); }
  int base_variable_count() const { return base_variable_count_; }

  AigBudgetResult run(const std::vector<int>& seed_rows = {}) {
    AigBudgetResult result;
    result.first_gate_choices_excluded = first_gate_choices_excluded_;
    result.first_gate_bounds_seconds = first_gate_bounds_seconds_;
    result.budget = budget_;
    result.topology_fence = topology_fence_;

    std::vector<int> cared_rows;
    cared_rows.reserve(care_.size());
    for (int row = 0; row < static_cast<int>(care_.size()); ++row) {
      // Every normalized AIG operator is zero-preserving. If row 0 is cared,
      // its required output phase is fixed by truth[0], so it needs no
      // simulation variables or row clauses in the initial abstraction.
      if (care_[static_cast<std::size_t>(row)] &&
          !(row == 0 && inverter_ == 0)) cared_rows.push_back(row);
    }

    int reused_rows = 0;
    if (options_.cegar) {
      for (int row : seed_rows) {
        if (row < 0 || static_cast<std::size_t>(row) >= care_.size() ||
            !care_[static_cast<std::size_t>(row)] || (row == 0 && inverter_ == 0))
          continue;
        if (!row_set_.count(row)) {
          add_row(row);
          ++reused_rows;
        }
      }
      cared_rows.erase(std::remove_if(cared_rows.begin(), cared_rows.end(),
          [&](int row) { return row_set_.count(row) != 0; }), cared_rows.end());
    }

    if (!options_.cegar_replay_rows.empty()) {
      std::vector<int> ordered;
      std::unordered_set<int> replay_seen;
      replay_rows_.clear();
      for (int row : options_.cegar_replay_rows) {
        if (row < 0 || static_cast<std::size_t>(row) >= care_.size() ||
            !care_[static_cast<std::size_t>(row)] ||
            (row == 0 && inverter_ == 0))
          throw std::invalid_argument("CEGAR replay rows must be cared, nonredundant assignments");
        if (!replay_seen.insert(row).second)
          throw std::invalid_argument("CEGAR replay sequence contains a duplicate row");
        if (!row_set_.count(row)) {
          replay_rows_.push_back(row);
          ordered.push_back(row);
        }
      }
      for (int row : cared_rows)
        if (!replay_seen.count(row)) ordered.push_back(row);
      cared_rows.swap(ordered);
    }

    if (options_.cegar && options_.cegar_replay_rows.empty() &&
        options_.cegar_row_policy == CegarRowPolicy::SeededRandom) {
      std::shuffle(cared_rows.begin(), cared_rows.end(), rng_);
    }
    const int requested_initial_rows =
        options_.cegar_row_policy == CegarRowPolicy::FirstCounterexample
            ? 1
            : options_.initial_rows;
    const int initial_count = options_.cegar
        ? std::max(0, std::min(requested_initial_rows - reused_rows,
                               static_cast<int>(cared_rows.size())))
        : static_cast<int>(cared_rows.size());
    if (options_.cegar && options_.cegar_replay_rows.empty() &&
        options_.cegar_row_policy == CegarRowPolicy::Diverse)
      diversify_rows(cared_rows, static_cast<std::size_t>(initial_count));
    if (options_.cegar && options_.cegar_replay_rows.empty() &&
        options_.cegar_row_policy == CegarRowPolicy::InformationGain)
      select_information_gain_rows(cared_rows, static_cast<std::size_t>(initial_count));
    for (int index = 0; index < initial_count; ++index) {
      add_row(cared_rows[static_cast<std::size_t>(index)]);
    }
    replay_position_ = std::min(static_cast<std::size_t>(initial_count),
                                replay_rows_.size());

    while (true) {
      if (options_.conflict_budget) {
        const auto used = solver_.stats().conflicts;
        if (used >= options_.conflict_budget) { result.status = AigStatus::Unknown; break; }
        solver_.set_limits(options_.conflict_budget - used, 0);
      }
      const Result solve_result = solver_.solve(assumptions_);
      if (solve_result == Result::Unknown) {
        result.status = AigStatus::Unknown;
        break;
      }
      if (solve_result == Result::Unsat) {
        result.status = AigStatus::Unsat;
        break;
      }

      decode_model(result.gates, result.output_node, result.output_inverted);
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
        result.status = AigStatus::Sat;
        break;
      }
      if (options_.cegar_row_policy == CegarRowPolicy::SeededRandom)
        std::shuffle(counterexamples.begin(), counterexamples.end(), rng_);
      std::size_t batch = 1;
      if (options_.cegar_refinement == CegarRefinement::Batch)
        batch = static_cast<std::size_t>(std::max(1, options_.cegar_batch_size));
      else if (options_.cegar_refinement == CegarRefinement::AllFailing)
        batch = counterexamples.size();
      else if (options_.cegar_refinement == CegarRefinement::Adaptive)
        batch = static_cast<std::size_t>(std::max(1, std::min(options_.cegar_batch_size,
                                                               1 + cegar_iterations_ / 2)));
      batch = std::min(batch, counterexamples.size());
      std::vector<int> selected_rows;
      selected_rows.reserve(batch);
      while (replay_position_ < replay_rows_.size() &&
             selected_rows.size() < batch) {
        const int row = replay_rows_[replay_position_++];
        if (!row_set_.count(row)) selected_rows.push_back(row);
      }
      if (selected_rows.size() < batch &&
          options_.cegar_row_policy == CegarRowPolicy::Diverse)
        diversify_rows(counterexamples, batch);
      if (selected_rows.size() < batch &&
          options_.cegar_row_policy == CegarRowPolicy::InformationGain)
        select_information_gain_rows(counterexamples, batch);
      for (int row : counterexamples) {
        if (selected_rows.size() >= batch) break;
        if (!row_set_.count(row) &&
            std::find(selected_rows.begin(), selected_rows.end(), row) == selected_rows.end())
          selected_rows.push_back(row);
      }
      for (int selected : selected_rows) {
        if (row_set_.count(selected))
          throw std::logic_error("CEGAR selected a row already in the encoding");
        if (std::find(counterexamples.begin(), counterexamples.end(), selected) !=
            counterexamples.end()) counterexample_rows_.push_back(selected);
        add_row(selected);
      }
      ++cegar_iterations_;
    }

    result.rows_added = static_cast<int>(row_set_.size());
    result.rows_reused = reused_rows;
    result.cegar_rows = row_order_;
    result.cegar_base_clause_count = base_clause_count_;
    result.cegar_base_variables = base_variable_count_;
    result.cegar_clause_offsets = cegar_clause_offsets_;
    result.cegar_round_variables = cegar_round_variables_;
    result.native_cardinality_used = native_cardinality_used_;
    result.counterexample_rows = counterexample_rows_;
    result.variables = solver_.variable_count();
    result.clauses = static_cast<int>(clauses_.size());
    result.stats = solver_.stats();
    if ((options_.produce_proof || options_.trace_cegar_cnf) && !defer_certificate_) {
      result.cnf = std::move(clauses_);
      const auto format_begin = options_.proof_timing ? std::chrono::steady_clock::now()
                                                     : std::chrono::steady_clock::time_point{};
      if (options_.lrup_proof && result.status == AigStatus::Unsat) {
        std::ostringstream proof;
        solver_.write_lrup(proof);
        result.lrup = proof.str();
        if (!proof) throw std::runtime_error("cannot finish encoding LRUP proof");
      } else if (options_.produce_proof && !options_.lrup_proof) {
        result.drup = solver_.drup_proof();
      }
      if (options_.proof_timing && options_.produce_proof && result.status == AigStatus::Unsat)
        result.proof_format_seconds = std::chrono::duration<double>(
            std::chrono::steady_clock::now() - format_begin).count();
    }
    return result;
  }

private:
  // Deterministic farthest-first selection, balancing cared output classes.
  // Only the requested prefix is ordered; ties use assignment index.
  void diversify_rows(std::vector<int>& rows, std::size_t count) const {
    std::vector<int> chosen(row_set_.begin(), row_set_.end());
    int classes[2] = {0,0};
    for (int row : chosen) ++classes[truth_[row]];
    auto distance = [](unsigned x) { int d=0; for(;x;x&=x-1) ++d; return d; };
    for (std::size_t i=0; i<count && i<rows.size(); ++i) {
      std::size_t best=i; int best_score=-1;
      for (std::size_t j=i;j<rows.size();++j) {
        int row=rows[j], d=n_+1;
        for(int old:chosen) d=std::min(d,distance(unsigned(row^old)));
        int score=2*d+(classes[truth_[row]]<=classes[1-truth_[row]]?1:0);
        if(score>best_score||(score==best_score&&row<rows[best])) {best=j;best_score=score;}
      }
      std::swap(rows[i],rows[best]); chosen.push_back(rows[i]); ++classes[truth_[rows[i]]];
    }
  }

  // Greedy entropy gain over target output, input-bit, and local
  // Boolean-derivative features. This is a row-ordering heuristic only: every
  // selected row is still checked and added as an exact truth-table clause.
  void select_information_gain_rows(std::vector<int>& rows, std::size_t count) {
    const std::size_t feature_count = static_cast<std::size_t>(1 + 2 * n_);
    using Counts = std::vector<std::array<int, 2>>;
    Counts counts(feature_count, {{0, 0}});
    auto features = [&](int row) {
      std::vector<int> values(feature_count, -1);
      values[0] = truth_[static_cast<std::size_t>(row)];
      for (int input = 0; input < n_; ++input) {
        values[static_cast<std::size_t>(1 + input)] = (row >> input) & 1;
        const int neighbor = row ^ (1 << input);
        if (care_[static_cast<std::size_t>(row)] && care_[static_cast<std::size_t>(neighbor)])
          values[static_cast<std::size_t>(1 + n_ + input)] =
              truth_[static_cast<std::size_t>(row)] != truth_[static_cast<std::size_t>(neighbor)];
      }
      return values;
    };
    auto entropy = [](int zero, int one) {
      const int total = zero + one;
      if (total == 0) return 0.0;
      double value = 0.0;
      for (int count : {zero, one}) {
        if (!count) continue;
        const double p = static_cast<double>(count) / total;
        value -= p * std::log2(p);
      }
      return value;
    };
    auto observe = [&](int row) {
      const auto values = features(row);
      for (std::size_t feature = 0; feature < values.size(); ++feature)
        if (values[feature] >= 0) ++counts[feature][static_cast<std::size_t>(values[feature])];
    };
    for (int row : row_order_) observe(row);

    const std::size_t limit = std::min(count, rows.size());
    for (std::size_t i = 0; i < limit; ++i) {
      std::size_t best = i;
      double best_gain = -std::numeric_limits<double>::infinity();
      std::size_t ties = 0;
      for (std::size_t j = i; j < rows.size(); ++j) {
        const auto values = features(rows[j]);
        double gain = 0.0;
        for (std::size_t feature = 0; feature < values.size(); ++feature) {
          const int value = values[feature];
          if (value < 0) continue;
          const auto& c = counts[feature];
          const double before = entropy(c[0], c[1]);
          gain += entropy(c[0] + (value == 0), c[1] + (value == 1)) - before;
        }
        if (gain > best_gain) {
          best = j;
          best_gain = gain;
          ties = 1;
        } else if (gain == best_gain) {
          ++ties;
          if ((rng_() % ties) == 0) best = j;
        }
      }
      std::swap(rows[i], rows[best]);
      observe(rows[i]);
    }
  }
  void initialize_topology_fence() {
    if (topology_fence_.empty()) return;
    int total = 0;
    for (int count : topology_fence_) {
      if (count <= 0) throw std::invalid_argument("topology fence levels must be positive");
      total += count;
    }
    if (total != budget_ || topology_fence_.back() != 1) {
      throw std::invalid_argument(
          "a single-output topology fence must sum to the budget and end in one gate");
    }

    node_levels_.assign(static_cast<std::size_t>(n_ + budget_), 0);
    gate_levels_.resize(static_cast<std::size_t>(budget_));
    int gate = 0;
    for (std::size_t level = 0; level < topology_fence_.size(); ++level) {
      for (int offset = 0; offset < topology_fence_[level]; ++offset) {
        const int depth = static_cast<int>(level) + 1;
        gate_levels_[static_cast<std::size_t>(gate)] = depth;
        node_levels_[static_cast<std::size_t>(n_ + gate)] = depth;
        ++gate;
      }
    }
  }

  bool has_topology_fence() const { return !topology_fence_.empty(); }

  bool adjacent_gates_share_level(int gate) const {
    return !has_topology_fence() ||
           gate_levels_[static_cast<std::size_t>(gate)] ==
               gate_levels_[static_cast<std::size_t>(gate + 1)];
  }

  int new_variable(VariableScope scope) {
    const int variable = ++next_variable_;
    solver_.set_variable_scope(variable, scope);
    return variable;
  }

  void add_clause(std::vector<int> clause) {
    if (options_.clause_insertion_order == ClauseInsertionOrder::Original) {
      clauses_.push_back(clause);
      solver_.add_clause(clause);
    } else {
      pending_clauses_.push_back(std::move(clause));
    }
  }

  void flush_clauses() {
    if (pending_clauses_.empty()) return;
    const auto order = options_.clause_insertion_order;
    if (order == ClauseInsertionOrder::ShortFirst) {
      std::stable_sort(pending_clauses_.begin(), pending_clauses_.end(),
          [](const auto& left, const auto& right) {
            return left.size() < right.size();
          });
    } else if (order == ClauseInsertionOrder::LongFirst) {
      std::stable_sort(pending_clauses_.begin(), pending_clauses_.end(),
          [](const auto& left, const auto& right) {
            return left.size() > right.size();
          });
    } else if (order == ClauseInsertionOrder::Lexicographic) {
      std::stable_sort(pending_clauses_.begin(), pending_clauses_.end());
    }
    for (const auto& clause : pending_clauses_) {
      clauses_.push_back(clause);
      solver_.add_clause(clause);
    }
    pending_clauses_.clear();
  }

  void preallocate_simulation_variables() {
    if (!options_.preallocate_simulation_variables) return;
    simulation_variables_.resize(care_.size());
    if (options_.factored_mux) argument_variables_.resize(care_.size());
    for (int row = 0; row < static_cast<int>(care_.size()); ++row) {
      if (!care_[static_cast<std::size_t>(row)] ||
          (row == 0 && inverter_ == 0)) continue;
      auto& values = simulation_variables_[static_cast<std::size_t>(row)];
      values.resize(static_cast<std::size_t>(budget_));
      for (int gate = 0; gate < budget_; ++gate) {
        const int variable = new_variable({VarRole::TruthValue, gate, row});
        values[static_cast<std::size_t>(gate)] = variable;
        solver_.set_variable_active(variable, false);
      }
      if (options_.factored_mux) {
        auto& args = argument_variables_[static_cast<std::size_t>(row)];
        args.resize(static_cast<std::size_t>(budget_));
        for (int gate = 0; gate < budget_; ++gate) {
          for (int side = 0; side < 2; ++side) {
            const int variable = new_variable({VarRole::GateArgument, gate, row});
            args[static_cast<std::size_t>(gate)][static_cast<std::size_t>(side)] = variable;
            solver_.set_variable_active(variable, false);
          }
        }
      }
    }
  }

  std::vector<int> add_exactly_one(const std::vector<int>& variables, int gate,
                                   bool require_prefix = false) {
    const bool native = !require_prefix &&
        options_.exactly_one == ExactlyOnePolicy::Native &&
        !options_.produce_proof && !options_.trace_cegar_cnf;
    if (native) {
      solver_.add_native_at_most_one(variables);
      native_cardinality_used_ = true;
      add_clause(variables);
      return {};
    }
    add_clause(variables);
    if (variables.size() <= 1) return {};
    const bool pairwise = !require_prefix &&
        (options_.exactly_one == ExactlyOnePolicy::Pairwise ||
         options_.exactly_one == ExactlyOnePolicy::Native ||
         (options_.exactly_one == ExactlyOnePolicy::Hybrid &&
          variables.size() <= static_cast<std::size_t>(std::max(2, options_.pairwise_threshold))));
    if (pairwise) {
      for (std::size_t left = 0; left < variables.size(); ++left)
        for (std::size_t right = left + 1; right < variables.size(); ++right)
          add_clause({-variables[left], -variables[right]});
      return {};
    }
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

  void exclude_first_gate_choices() {
    const auto begin = std::chrono::steady_clock::now();
    const auto floors = certified_first_gate_floors(n_, truth_, care_);
    const auto& ops = operations_.front();
    for (const auto& pair : pairs_.front()) {
      const auto index = static_cast<std::size_t>(pair.second * (pair.second - 1) / 2 + pair.first);
      const auto& lower = floors.at(index);
      if (*std::min_element(lower.begin(), lower.end()) > budget_) {
        add_clause({-pair.variable});
        first_gate_choices_excluded_ += 4;
        continue;
      }
      for (int op = 0; op < 4; ++op) {
        if (lower[op] <= budget_) continue;
        ++first_gate_choices_excluded_;
        if (options_.truth_table_operators) {
          add_clause({-pair.variable, (op & 1) ? -ops[0] : ops[0],
                                      (op & 2) ? -ops[1] : ops[1]});
        } else {
          add_clause({-pair.variable, -ops[op]});
        }
      }
    }
    first_gate_bounds_seconds_ = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - begin).count();
  }

  void create_structural_variables() {
    pairs_.resize(static_cast<std::size_t>(budget_));
    operations_.resize(static_cast<std::size_t>(budget_));
    const int operation_variable_count = options_.truth_table_operators ? 3 : 4;
    std::vector<int> previous_pair_prefix;

    for (int gate = 0; gate < budget_; ++gate) {
      const int node = n_ + gate;
      const int gate_level = has_topology_fence()
          ? gate_levels_[static_cast<std::size_t>(gate)]
          : -1;
      if (has_topology_fence() && gate > 0 &&
          gate_level != gate_levels_[static_cast<std::size_t>(gate - 1)]) {
        previous_pair_prefix.clear();
      }
      auto& pairs = pairs_[static_cast<std::size_t>(gate)];
      int full_domain_rank = 0;
      for (int second = 0; second < node; ++second) {
        for (int first = 0; first < second; ++first) {
          if (has_topology_fence()) {
            const int first_level = node_levels_[static_cast<std::size_t>(first)];
            const int second_level = node_levels_[static_cast<std::size_t>(second)];
            if (first_level >= gate_level || second_level >= gate_level ||
                (first_level != gate_level - 1 &&
                 second_level != gate_level - 1)) {
              continue;
            }
          }
          const int pair_rank = full_domain_rank++;
          bool prune_pair = false;
          if (options_.prune_output_canalization && gate + 1 == budget_) {
            bool impossible_output_fanin = false;
            for (int input : {first, second}) {
              if (input < n_ && !target_can_be_canalizing(input))
                impossible_output_fanin = true;
            }
            prune_pair = impossible_output_fanin;
          }
          const int selector = new_variable({VarRole::FaninSelector, gate, -1});
          pairs.push_back({first, second, selector, pair_rank});
          if (prune_pair) add_clause({-selector});
        }
      }
      std::vector<int> pair_variables;
      pair_variables.reserve(pairs.size());
      for (const PairSelector& pair : pairs) pair_variables.push_back(pair.variable);
      const bool prefix_colex_here = options_.colex_fanins &&
          options_.prefix_colex;
      auto prefix = add_exactly_one(pair_variables, gate, prefix_colex_here);
      if (prefix_colex_here) {
        // With exactly one selector, prefix[i] iff the selected rank is <= i.
        // In a fence, each level has the same pair domain; reset at level
        // boundaries and order selectors only within their own level.
        // Enforce previous rank <= current rank at shared thresholds.
        for (std::size_t i = 0; i < previous_pair_prefix.size(); ++i) {
          add_clause({-prefix[i], previous_pair_prefix[i]});
        }
        previous_pair_prefix = std::move(prefix);
      } else {
        previous_pair_prefix.clear();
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
      if (options_.monotone) {
        // op_value: 0 = a&b, 1 = a&!b, 2 = !a&b, 3 = a|b. Keep AND and OR.
        if (options_.truth_table_operators)
          throw std::invalid_argument("--monotone needs the one-hot operator encoding");
        add_clause({-ops[1]});
        add_clause({-ops[2]});
      }
    }
  }

  void add_operator_order(int current_pair, int next_pair,
                          const std::array<int, 4>& current,
                          const std::array<int, 4>& next) {
    if (options_.truth_table_operators &&
        options_.operator_order_policy == OperatorOrderPolicy::Native) {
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
    const auto rank = [this](int op) {
      if (options_.operator_order_policy == OperatorOrderPolicy::PercyAig) {
        if (op == 1) return 2;
        if (op == 2) return 1;
      }
      return op;
    };
    if (options_.truth_table_operators) {
      // The two low-row truth variables are the binary operator code: bit 0
      // is row 01 and bit 1 is row 10. Forbid every pair not strictly ordered
      // under the selected convention.
      for (int current_op = 0; current_op < 4; ++current_op) {
        for (int next_op = 0; next_op < 4; ++next_op) {
          if (rank(current_op) < rank(next_op)) continue;
          std::vector<int> clause{-current_pair, -next_pair};
          clause.push_back((current_op & 1) ? -current[0] : current[0]);
          clause.push_back((current_op & 2) ? -current[1] : current[1]);
          clause.push_back((next_op & 1) ? -next[0] : next[0]);
          clause.push_back((next_op & 2) ? -next[1] : next[1]);
          add_clause(std::move(clause));
        }
      }
      return;
    }
    for (int current_op = 0; current_op < 4; ++current_op) {
      for (int next_op = 0; next_op < 4; ++next_op) {
        if (rank(current_op) < rank(next_op)) continue;
        add_clause({-current_pair, -next_pair,
                    -current[static_cast<std::size_t>(current_op)],
                    -next[static_cast<std::size_t>(next_op)]});
      }
    }
  }

  void add_minimum_search_constraints() {
    if (options_.essential_input_coverage) {
      for (int input = 0; input < n_; ++input) {
        bool essential = false;
        for (std::size_t row = 0; row < care_.size() && !essential; ++row) {
          if (((row >> input) & 1U) != 0) continue;
          const std::size_t other = row | (std::size_t{1} << input);
          essential = care_[row] && care_[other] && truth_[row] != truth_[other];
        }
        if (!essential) continue;
        std::vector<int> readers;
        for (const auto& gate_pairs : pairs_)
          for (const PairSelector& pair : gate_pairs)
            if (pair.first == input || pair.second == input)
              readers.push_back(pair.variable);
        add_clause(std::move(readers));
      }
    }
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
      const bool same_level = adjacent_gates_share_level(gate);

      for (const PairSelector& current : current_pairs) {
        if (same_level && options_.colex_fanins &&
            !options_.prefix_colex) {
          for (const PairSelector& next : next_pairs)
            if (next.rank < current.rank)
              add_clause({-current.variable, -next.variable});
        }
        if (same_level && options_.operator_order) {
          const auto next = std::find_if(next_pairs.begin(), next_pairs.end(),
              [&current](const PairSelector& candidate) {
                return candidate.rank == current.rank;
              });
          if (next != next_pairs.end())
            add_operator_order(current.variable, next->variable, current_ops, next_ops);
        }
      }
    }

    if (options_.full_no_reapplication) {
      add_full_no_reapplication();
    } else if (options_.basic_no_reapplication) {
      add_basic_no_reapplication();
    }
    if (options_.signed_reconvergence_no_reapplication)
      add_signed_reconvergence_no_reapplication();
    const bool symvar_on = options_.symmetric_input_order > 0 ||
        (options_.symmetric_input_order < 0 && symvar_proved_compatible());
    if (symvar_on) add_symmetric_input_order();
    if (options_.signed_symmetry_order > 0 ||
        (options_.signed_symmetry_order < 0 && symvar_proved_compatible()))
      add_signed_symmetry_order(symvar_on);
    if (options_.cofactor_reader_caps || options_.residual_frontier)
      add_cofactor_reader_caps();
    if (options_.single_reader_constraints) add_single_reader_constraints();
    if (options_.recursive_gate_elimination) add_recursive_gate_elimination();
    if (options_.signed_path_constraints) add_signed_path_constraints();
  }

  bool input_is_binate(int input) const {
    bool positive_sensitivity = false;
    bool negative_sensitivity = false;
    for (std::size_t row = 0; row < care_.size(); ++row) {
      if (((row >> input) & 1U) != 0) continue;
      const std::size_t one_row = row | (std::size_t{1} << input);
      if (!care_[row] || !care_[one_row]) continue;
      positive_sensitivity |= !truth_[row] && truth_[one_row];
      negative_sensitivity |= truth_[row] && !truth_[one_row];
    }
    return positive_sensitivity && negative_sensitivity;
  }

  void add_signed_path_constraints() {
    bool any_binate = false;
    for (int i = 0; i < n_; ++i) any_binate |= input_is_binate(i);
    if (!any_binate) return;
    const int node_count = n_ + budget_;
    std::vector<int> positive(static_cast<std::size_t>(node_count));
    std::vector<int> negative(static_cast<std::size_t>(node_count));
    for (int node = 0; node < node_count; ++node) {
      positive[static_cast<std::size_t>(node)] =
          new_variable({VarRole::Auxiliary, node >= n_ ? node - n_ : -1, -1});
      negative[static_cast<std::size_t>(node)] =
          new_variable({VarRole::Auxiliary, node >= n_ ? node - n_ : -1, -1});
    }
    const int output_node = node_count - 1;
    if (inverter_ == 0) {
      add_clause({fixed_output_phase_ ? -positive[static_cast<std::size_t>(output_node)]
                                      : positive[static_cast<std::size_t>(output_node)]});
      add_clause({fixed_output_phase_ ? negative[static_cast<std::size_t>(output_node)]
                                      : -negative[static_cast<std::size_t>(output_node)]});
    } else {
      add_clause({inverter_, positive[static_cast<std::size_t>(output_node)]});
      add_clause({-inverter_, -positive[static_cast<std::size_t>(output_node)]});
      add_clause({-inverter_, negative[static_cast<std::size_t>(output_node)]});
      add_clause({inverter_, -negative[static_cast<std::size_t>(output_node)]});
    }

    std::vector<std::array<std::vector<int>, 2>> supports(node_count);
    for (int gate = budget_ - 1; gate >= 0; --gate) {
      const int node = n_ + gate;
      const auto& ops = operations_[gate];
      for (int side = 0; side < 2; ++side) {
        int neg = ops[side == 0 ? 2 : 1];
        if (options_.truth_table_operators) {
          neg = new_variable({VarRole::Auxiliary, gate, -1});
          int a = side == 0 ? -ops[0] : ops[0];
          int b = side == 0 ? ops[1] : -ops[1];
          add_clause({-neg, a}); add_clause({-neg, b}); add_clause({-a, -b, neg});
        }
        std::array<int, 2> paths{};
        for (int pol = 0; pol < 2; ++pol) {
          int normal = pol ? negative[node] : positive[node];
          int reversed = pol ? positive[node] : negative[node];
          int v = paths[pol] = new_variable({VarRole::Auxiliary, gate, -1});
          add_clause({neg, -v, normal}); add_clause({neg, v, -normal});
          add_clause({-neg, -v, reversed}); add_clause({-neg, v, -reversed});
        }
        // Group all pair selectors that choose the same source on this side.
        std::vector<std::vector<int>> select(node);
        for (const auto& pair : pairs_[gate])
          select[side ? pair.second : pair.first].push_back(pair.variable);
        for (int source = 0; source < node; ++source) {
          auto& choices = select[source];
          if (choices.empty()) continue;
          int selected = choices[0];
          if (choices.size() > 1) {
            selected = new_variable({VarRole::ReadOrUse, gate, -1});
            for (int choice : choices) add_clause({-choice, selected});
            choices.push_back(-selected); add_clause(std::move(choices));
          }
          for (int pol = 0; pol < 2; ++pol) {
            int term = new_variable({VarRole::Auxiliary, gate, -1});
            int path = pol ? negative[source] : positive[source];
            add_clause({-term, selected}); add_clause({-term, paths[pol]});
            add_clause({-selected, -paths[pol], term}); add_clause({-term, path});
            supports[source][pol].push_back(term);
          }
        }
      }
    }

    for (int node = 0; node < output_node; ++node) {
      std::vector<int> positive_support{-positive[static_cast<std::size_t>(node)]};
      positive_support.insert(positive_support.end(),
          supports[static_cast<std::size_t>(node)][0].begin(),
          supports[static_cast<std::size_t>(node)][0].end());
      add_clause(std::move(positive_support));
      std::vector<int> negative_support{-negative[static_cast<std::size_t>(node)]};
      negative_support.insert(negative_support.end(),
          supports[static_cast<std::size_t>(node)][1].begin(),
          supports[static_cast<std::size_t>(node)][1].end());
      add_clause(std::move(negative_support));
    }
    for (int input = 0; input < n_; ++input) {
      if (!input_is_binate(input)) continue;
      add_clause({positive[static_cast<std::size_t>(input)]});
      add_clause({negative[static_cast<std::size_t>(input)]});
    }
  }

  bool target_can_be_canalizing(int input) const {
    std::array<int, 2> fixed_value{{-1, -1}};
    std::array<bool, 2> conflicting{{false, false}};
    for (std::size_t row = 0; row < care_.size(); ++row) {
      if (!care_[row]) continue;
      const int input_value = static_cast<int>((row >> input) & 1U);
      const int output_value = static_cast<int>(truth_[row]);
      if (fixed_value[static_cast<std::size_t>(input_value)] < 0)
        fixed_value[static_cast<std::size_t>(input_value)] = output_value;
      else if (fixed_value[static_cast<std::size_t>(input_value)] != output_value)
        conflicting[static_cast<std::size_t>(input_value)] = true;
    }
    // A restriction with no cared rows is compatible with either constant.
    return !conflicting[0] || !conflicting[1];
  }

  int restricted_support_lower_bound(const std::vector<int>& inputs,
                                     int assignment) const {
    if (options_.residual_frontier || options_.complexity_bounds ||
        options_.fanout_elimination_bound ||
        options_.trust_archived_bounds ||
        options_.recursive_gate_elimination)
      return restricted_circuit_lower_bound(n_, truth_, care_, inputs, assignment,
                                            options_.trust_archived_bounds,
                                            options_.fanout_elimination_bound);
    std::vector<int> fixed(static_cast<std::size_t>(n_), -1);
    for (std::size_t index = 0; index < inputs.size(); ++index)
      fixed[static_cast<std::size_t>(inputs[index])] =
          (assignment >> index) & 1;

    int support = 0;
    for (int input = 0; input < n_; ++input) {
      if (fixed[static_cast<std::size_t>(input)] >= 0) continue;
      bool essential = false;
      for (std::size_t row = 0; row < care_.size() && !essential; ++row) {
        if (((row >> input) & 1U) != 0) continue;
        bool matches = true;
        for (int restricted = 0; restricted < n_; ++restricted) {
          if (fixed[static_cast<std::size_t>(restricted)] >= 0 &&
              static_cast<int>((row >> restricted) & 1U) !=
                  fixed[static_cast<std::size_t>(restricted)]) {
            matches = false;
            break;
          }
        }
        const std::size_t other = row | (std::size_t{1} << input);
        if (matches && care_[row] && care_[other] && truth_[row] != truth_[other])
          essential = true;
      }
      if (essential) ++support;
    }
    // Any two-input circuit for a function with s essential variables needs
    // at least s-1 gates: its output cone must connect those s inputs.
    return std::max(0, support - 1);
  }

  std::uint64_t binomial_capped(int n, int k, std::uint64_t cap) const {
    if (k < 0 || k > n) return 0;
    k = std::min(k, n - k);
    std::uint64_t value = 1;
    for (int index = 1; index <= k; ++index) {
      const std::uint64_t numerator = static_cast<std::uint64_t>(n - k + index);
      if (value > cap / numerator) return cap + 1;
      value = value * numerator / static_cast<std::uint64_t>(index);
      if (value > cap) return cap + 1;
    }
    return value;
  }

  void add_at_most(const std::vector<int>& variables, int limit) {
    if (limit < 0) {
      add_clause({});
      return;
    }
    if (limit >= static_cast<int>(variables.size())) return;
    constexpr std::uint64_t kClauseBudget = 20000;
    if (binomial_capped(static_cast<int>(variables.size()), limit + 1,
                        kClauseBudget) > kClauseBudget) {
      // Sequential threshold counter: prefix[i][j] means >= j+1 of the
      // first i+1 inputs are true. Only forward implications are necessary.
      std::vector<int> prev;
      for (int v : variables) {
        if (limit == 0) { add_clause({-v}); continue; }
        std::vector<int> curr;
        for (int j = 0; j < std::min(limit, static_cast<int>(prev.size()) + 1); ++j)
          curr.push_back(new_variable({VarRole::Auxiliary, -1, -1}));
        add_clause({-v, curr[0]});
        for (std::size_t j = 0; j < prev.size(); ++j) {
          add_clause({-prev[j], curr[j]});
          if (j + 1 < curr.size()) add_clause({-prev[j], -v, curr[j+1]});
          else add_clause({-prev[j], -v});
        }
        prev = std::move(curr);
      }
      return;
    }
    std::vector<int> selected;
    selected.reserve(static_cast<std::size_t>(limit + 1));
    const auto emit = [&](auto&& self, int start, int remaining) -> void {
      if (remaining == 0) {
        std::vector<int> clause;
        clause.reserve(selected.size());
        for (int variable : selected) clause.push_back(-variable);
        add_clause(std::move(clause));
        return;
      }
      const int stop = static_cast<int>(variables.size()) - remaining;
      for (int index = start; index <= stop; ++index) {
        selected.push_back(variables[static_cast<std::size_t>(index)]);
        self(self, index + 1, remaining - 1);
        selected.pop_back();
      }
    };
    emit(emit, 0, limit + 1);
  }

  void add_cofactor_reader_caps() {
    const int maximum_subset = std::min(std::max(1, options_.max_reader_subset_size), n_);
    for (int subset_size = 1; subset_size <= maximum_subset; ++subset_size) {
      std::vector<int> subset;
      const auto visit_subsets = [&](auto&& self, int next) -> void {
        if (static_cast<int>(subset.size()) == subset_size) {
          int residual_lb = 0;
          const int assignments = 1 << subset_size;
          for (int assignment = 0; assignment < assignments; ++assignment)
            residual_lb = std::max(residual_lb,
                restricted_support_lower_bound(subset, assignment));
          const int reader_limit = budget_ - residual_lb;
          if (reader_limit < 0) { add_clause({}); return; }
          if (reader_limit >= budget_) return;
          std::vector<int> readers;
          readers.reserve(static_cast<std::size_t>(budget_));
          for (int gate = 0; gate < budget_; ++gate) {
            std::vector<int> relevant_selectors;
            for (const PairSelector& pair : pairs_[static_cast<std::size_t>(gate)]) {
              const bool reads_restricted_input =
                  (pair.first < n_ && std::find(subset.begin(), subset.end(), pair.first) != subset.end()) ||
                  (pair.second < n_ && std::find(subset.begin(), subset.end(), pair.second) != subset.end());
              if (reads_restricted_input) relevant_selectors.push_back(pair.variable);
            }
            if (relevant_selectors.empty()) continue;
            if (reader_limit == 0) {
              for (int selector : relevant_selectors) add_clause({-selector});
              continue;
            }
            if (relevant_selectors.size() == 1) {
              readers.push_back(relevant_selectors.front());
              continue;
            }
            const int reader = new_variable({VarRole::Auxiliary, gate, -1});
            for (int selector : relevant_selectors) add_clause({-selector, reader});
            std::vector<int> reader_definition{-reader};
            reader_definition.insert(reader_definition.end(), relevant_selectors.begin(),
                                     relevant_selectors.end());
            add_clause(std::move(reader_definition));
            readers.push_back(reader);
          }
          add_at_most(readers, reader_limit);
          return;
        }
        const int needed = subset_size - static_cast<int>(subset.size());
        for (int input = next; input <= n_ - needed; ++input) {
          subset.push_back(input);
          self(self, input + 1);
          subset.pop_back();
        }
      };
      visit_subsets(visit_subsets, 0);
    }
  }

  // If the target depends on input i for both values of j, a gate
  // combining those inputs cannot be the only direct reader of i.
  bool depends_under(int i, int j, int a) const {
    for (std::size_t r = 0; r < care_.size(); ++r) {
      if (((r >> i) & 1U) || static_cast<int>((r >> j) & 1U) != a) continue;
      const auto other = r | (std::size_t{1} << i);
      if (care_[r] && care_[other] && truth_[r] != truth_[other]) return true;
    }
    return false;
  }

  void add_single_reader_constraints() {
    std::vector<std::vector<bool>> needs_other(n_, std::vector<bool>(n_, false));
    for (int i = 0; i < n_; ++i) for (int j = 0; j < n_; ++j)
      if (i != j) needs_other[i][j] = depends_under(i,j,0) && depends_under(i,j,1);
    std::vector<std::vector<int>> uses(n_, std::vector<int>(budget_, 0));
    for (int gate = 0; gate < budget_; ++gate) for (int i = 0; i < n_; ++i) {
      std::vector<int> read;
      for (const auto& pair : pairs_[gate])
        if (pair.first == i || pair.second == i) read.push_back(pair.variable);
      if (read.empty()) continue;
      if (read.size() == 1) { uses[i][gate] = read[0]; continue; }
      int v = new_variable({VarRole::ReadOrUse, gate, -1});
      uses[i][gate] = v;
      for (int s : read) add_clause({-s,v});
      read.push_back(-v); add_clause(std::move(read));
    }
    for (int gate = 0; gate < budget_; ++gate) for (const auto& pair : pairs_[gate]) {
      if (pair.second >= n_) continue;
      for (int i : {pair.first, pair.second}) {
        int j = i == pair.first ? pair.second : pair.first;
        if (!needs_other[i][j]) continue;
        std::vector<int> clause{-pair.variable};
        for (int other=0; other<budget_; ++other)
          if (other != gate && uses[i][other]) clause.push_back(uses[i][other]);
        add_clause(std::move(clause));
      }
    }
  }

  // Sufficient (not exhaustive) symbolic constant propagation under a
  // restriction. A gate with a constant operand disappears; a controlling
  // operand additionally makes its output constant. Each gate is counted once.
  // Nonconstant aliases are not tracked: that only weakens the bound.
  void add_elimination_for_restriction(const std::vector<int>& inputs,
                                       int assignment, int limit) {
    if (limit < 0) { add_clause({}); return; }
    if (limit >= budget_) return;
    // 0 = unavailable constant flag; -1 is not used as a sentinel here.
    // Primary fixed signals use a shared true literal.
    const int yes = new_variable({VarRole::Auxiliary, -1, -1});
    add_clause({yes});
    std::vector<std::array<int,2>> constants(n_+budget_, {{0,0}});
    for (std::size_t i=0;i<inputs.size();++i)
      constants[inputs[i]][(assignment>>i)&1]=yes;
    std::vector<int> eliminated;
    for (int gate=0;gate<budget_;++gate) {
      const int node=n_+gate;
      auto& out=constants[node];
      out[0]=new_variable({VarRole::Auxiliary,gate,-1});
      out[1]=new_variable({VarRole::Auxiliary,gate,-1});
      add_clause({-out[0],-out[1]});
      int gone=new_variable({VarRole::Auxiliary,gate,-1});
      eliminated.push_back(gone);
      // Factor constant-input detection by fanin position, then evaluate the
      // four operator possibilities only once per gate.
      std::array<std::array<int,2>,2> arg{};
      for (int side=0;side<2;++side) for(int a=0;a<2;++a)
        arg[side][a]=new_variable({VarRole::Auxiliary,gate,-1});
      for (const auto& pair:pairs_[gate]) for(int side=0;side<2;++side) {
        int source=side?pair.second:pair.first;
        for(int a=0;a<2;++a) if(constants[source][a])
          add_clause({-pair.variable,-constants[source][a],arg[side][a]});
      }
      for(int side=0;side<2;++side) for(int a=0;a<2;++a)
        add_clause({-arg[side][a],gone});
      const auto& ops=operations_[gate];
      for(int op=0;op<4;++op) {
        std::vector<int> not_op;
        if(options_.truth_table_operators) {
          not_op={(op&1)?-ops[0]:ops[0],(op&2)?-ops[1]:ops[1]};
        } else not_op={-ops[op]};
        for(int side=0;side<2;++side) for(int a=0;a<2;++a) {
          bool v0=side?op_value(op,0,a):op_value(op,a,0);
          bool v1=side?op_value(op,1,a):op_value(op,a,1);
          if(v0==v1) { auto c=not_op; c.push_back(-arg[side][a]);
            c.push_back(out[v0]); add_clause(std::move(c)); }
        }
        for(int a=0;a<2;++a) for(int b=0;b<2;++b) {
          auto c=not_op; c.push_back(-arg[0][a]); c.push_back(-arg[1][b]);
          c.push_back(out[op_value(op,a,b)]); add_clause(std::move(c));
        }
      }
    }
    add_at_most(eliminated,limit);
  }

  void add_recursive_gate_elimination() {
    // The threshold avoids paying for large encodings on loose restrictions.
    const int max_subset=std::min(n_,std::max(1,options_.max_reader_subset_size));
    for(int size=1;size<=max_subset;++size) {
      std::vector<int> subset;
      const auto visit=[&](auto&& self,int next)->void {
        if(static_cast<int>(subset.size())==size) {
          for(int a=0;a<(1<<size);++a) {
            int lb=restricted_support_lower_bound(subset,a);
            int limit=budget_-lb;
            if(limit<=options_.elimination_max_slack)
              add_elimination_for_restriction(subset,a,limit);
          }
          return;
        }
        for(int i=next;i<=n_-(size-static_cast<int>(subset.size()));++i) {
          subset.push_back(i); self(self,i+1); subset.pop_back();
        }
      }; visit(visit,0);
    }
  }

  // Swapping inputs i and j preserves the specification: the care set is
  // closed under the swap and the target agrees on swapped care rows.
  bool inputs_symmetric(int i, int j) const {
    for (std::size_t row = 0; row < care_.size(); ++row) {
      if (!care_[row]) continue;
      const std::size_t bi = (row >> i) & 1U, bj = (row >> j) & 1U;
      if (bi == bj) continue;
      const std::size_t swapped = row ^ ((std::size_t{1} << i) | (std::size_t{1} << j));
      if (!care_[swapped] || truth_[swapped] != truth_[row]) return false;
    }
    return true;
  }

  // For symmetric inputs i < j: a gate reading j but not i needs an earlier
  // gate reading i. used[g] means "some gate <= g reads i"; only its
  // forward direction (used[g] -> a reader at <= g) is needed, so any model
  // of the original constraints extends by setting used[g] to the truth.
  // The symvar proof (AUDIT_20261129.md) shows a minimum circuit meeting
  // symvar together with all-steps-used, output-last, colex fanins, the
  // native operator order and basic no-reapplication/absorption, and hence
  // with any subset of them. Encoding-only choices (operator encoding,
  // cardinality, prefix colex, branching, cubes) do not change the solution
  // set. Every other pruning rule is outside the proof, so auto mode skips symvar.
  bool symvar_proved_compatible() const {
    // A DRUP certificate refutes the CNF including its symmetry breaks, so it
    // rests on the symvar argument exactly as on colex and the operator order.
    // The monotone basis is outside that argument's proof.
    return topology_fence_.empty() && symmetry_options_proved_compatible(options_);
  }

  void add_symmetric_input_order() {
    if (budget_ < 1) return;
    for (int i = 0; i < n_; ++i) {
      std::vector<int> partners;
      for (int j = i + 1; j < n_; ++j)
        if (inputs_symmetric(i, j)) partners.push_back(j);
      if (partners.empty()) continue;
      std::vector<int> used(static_cast<std::size_t>(budget_), 0);
      for (int gate = 0; gate + 1 < budget_; ++gate) {
        used[static_cast<std::size_t>(gate)] = new_variable({VarRole::Auxiliary, gate, -1});
        std::vector<int> clause{-used[static_cast<std::size_t>(gate)]};
        if (gate > 0) clause.push_back(used[static_cast<std::size_t>(gate - 1)]);
        for (const PairSelector& pair : pairs_[static_cast<std::size_t>(gate)])
          if (pair.first == i || pair.second == i) clause.push_back(pair.variable);
        add_clause(std::move(clause));
      }
      for (int j : partners) {
        for (int gate = 0; gate < budget_; ++gate) {
          for (const PairSelector& pair : pairs_[static_cast<std::size_t>(gate)]) {
            const bool reads_j = pair.first == j || pair.second == j;
            const bool reads_i = pair.first == i || pair.second == i;
            if (!reads_j || reads_i) continue;
            if (gate == 0) add_clause({-pair.variable});
            else add_clause({-pair.variable, used[static_cast<std::size_t>(gate - 1)]});
          }
        }
      }
    }
  }

  // Signed-symmetry order (generalizes symvar). For a specification symmetry
  // tau with moved set S = {i : map[i] != i or i negated}, let u be the first
  // gate reading S. Forbid u's pair p when colex(map(p)) < colex(p). Proof
  // (AUDIT_20261129.md, "Signed-symmetry order"): C o tau has the same pairs
  // except inputs renamed by map, gates before u are unchanged, and input
  // negations are absorbed by renormalizing ops downstream of S (pairs fixed).
  // So a violating K-minimal circuit would have a K-smaller image in M.
  static int colex_rank(int a, int b) {
    if (a > b) std::swap(a, b);
    return b * (b - 1) / 2 + a;
  }
  void add_signed_symmetry_order(bool skip_plain_swaps) {
    if (budget_ < 1) return;
    const auto symmetries = find_input_symmetries(
        n_, truth_, care_, static_cast<std::size_t>(std::max(0, options_.symmetry_limit)));
    for (const InputSymmetry& symmetry : *symmetries) {
      std::vector<char> moved(static_cast<std::size_t>(n_), 0);
      int moved_count = 0;
      for (int i = 0; i < n_; ++i) {
        moved[static_cast<std::size_t>(i)] =
            symmetry.map[static_cast<std::size_t>(i)] != i || ((symmetry.negate >> i) & 1U);
        moved_count += moved[static_cast<std::size_t>(i)];
      }
      if (skip_plain_swaps && symmetry.negate == 0 && moved_count == 2) continue;
      const auto reads_moved = [&](const PairSelector& pair) {
        return (pair.first < n_ && moved[static_cast<std::size_t>(pair.first)]) ||
               (pair.second < n_ && moved[static_cast<std::size_t>(pair.second)]);
      };
      const auto mapped = [&](int node) {
        return node < n_ ? symmetry.map[static_cast<std::size_t>(node)] : node;
      };
      std::vector<int> used(static_cast<std::size_t>(budget_), 0);
      bool any_forbidden = false;
      for (int gate = 0; gate < budget_ && !any_forbidden; ++gate)
        for (const PairSelector& pair : pairs_[static_cast<std::size_t>(gate)])
          if (colex_rank(mapped(pair.first), mapped(pair.second)) <
              colex_rank(pair.first, pair.second)) { any_forbidden = true; break; }
      if (!any_forbidden) continue;
      for (int gate = 0; gate + 1 < budget_; ++gate) {
        used[static_cast<std::size_t>(gate)] = new_variable({VarRole::Auxiliary, gate, -1});
        std::vector<int> clause{-used[static_cast<std::size_t>(gate)]};
        if (gate > 0) clause.push_back(used[static_cast<std::size_t>(gate - 1)]);
        for (const PairSelector& pair : pairs_[static_cast<std::size_t>(gate)])
          if (reads_moved(pair)) clause.push_back(pair.variable);
        add_clause(std::move(clause));
      }
      for (int gate = 0; gate < budget_; ++gate) {
        for (const PairSelector& pair : pairs_[static_cast<std::size_t>(gate)]) {
          if (colex_rank(mapped(pair.first), mapped(pair.second)) >=
              colex_rank(pair.first, pair.second)) continue;
          if (gate == 0) add_clause({-pair.variable});
          else add_clause({-pair.variable, used[static_cast<std::size_t>(gate - 1)]});
        }
      }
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
              if ((op == 0 && !options_.basic_and_absorption) ||
                  (op == 3 && !options_.basic_or_absorption)) continue;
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

  void add_signed_reconvergence_no_reapplication() {
    // Normalized operators are signed products: 0=(+,+), 1=(+,-),
    // 2=(-,+), 3=NOT((-,-)). The consumer's code gives the effective
    // literal phases on its two selected inputs; a producer coded 3 adds
    // one more phase flip to every read of its output.
    constexpr std::array<std::array<int, 2>, 4> phase{{
        {{0, 0}}, {{0, 1}}, {{1, 0}}, {{1, 1}}}};
    // truth_table_operators stores (row 1, row 2, row 3), i.e. low, high,
    // and their equality bit. These are the exact codewords for ops 0..3.
    constexpr std::array<std::array<int, 3>, 4> truth_code{{
        {{0, 0, 1}}, {{1, 0, 0}}, {{0, 1, 0}}, {{1, 1, 1}}}};
    const auto add_operator_mismatch = [&](std::vector<int>& clause,
                                           int gate, int op) {
      const auto& vars = operations_[static_cast<std::size_t>(gate)];
      if (options_.truth_table_operators) {
        for (int bit = 0; bit < 3; ++bit) {
          const int variable = vars[static_cast<std::size_t>(bit)];
          clause.push_back(truth_code[static_cast<std::size_t>(op)]
                                      [static_cast<std::size_t>(bit)]
                               ? -variable : variable);
        }
      } else {
        clause.push_back(-vars[static_cast<std::size_t>(op)]);
      }
    };

    for (int first_gate = 0; first_gate < budget_; ++first_gate) {
      const int first_node = n_ + first_gate;
      for (int second_gate = first_gate + 1; second_gate < budget_; ++second_gate) {
        const int second_node = n_ + second_gate;
        for (int consumer_gate = second_gate + 1; consumer_gate < budget_; ++consumer_gate) {
          const auto& first_pairs = pairs_[static_cast<std::size_t>(first_gate)];
          const auto& second_pairs = pairs_[static_cast<std::size_t>(second_gate)];
          const auto& consumer_pairs = pairs_[static_cast<std::size_t>(consumer_gate)];
          for (const PairSelector& a : first_pairs) {
            for (const PairSelector& b : second_pairs) {
              int shared = -1;
              int other_a = -1, other_b = -1;
              for (int x : {a.first, a.second}) {
                for (int y : {b.first, b.second}) {
                  if (x == y) {
                    if (shared != -1) { shared = -2; break; }
                    shared = x;
                  }
                }
                if (shared == -2) break;
              }
              if (shared < 0) continue;
              other_a = a.first == shared ? a.second : a.first;
              other_b = b.first == shared ? b.second : b.first;
              if (other_a == other_b) continue;
              const int lo = std::min(first_node, second_node);
              const int hi = std::max(first_node, second_node);
              for (const PairSelector& c : consumer_pairs) {
                if (c.first != lo || c.second != hi) continue;
                for (int op_a = 0; op_a < 4; ++op_a) {
                  for (int op_b = 0; op_b < 4; ++op_b) {
                    // Sign of the shared literal in each producer's product.
                    const int shared_a = (a.first == shared ? phase[op_a][0] : phase[op_a][1]);
                    const int shared_b = (b.first == shared ? phase[op_b][0] : phase[op_b][1]);
                    const bool same_shared_literal = shared_a == shared_b;
                    if (!same_shared_literal && options_.truth_table_operators) {
                      // Opposite producer phases allow only the consumer
                      // operator whose two effective reads are both negative.
                      // The truth-table encoding's parity constraints make
                      // the third operator bit a function of the first two,
                      // so two implications select that one codeword instead
                      // of excluding the other three codewords individually.
                      int allowed_op = -1;
                      for (int op_c = 0; op_c < 4; ++op_c) {
                        int read_a = (c.first == first_node ? phase[op_c][0] : phase[op_c][1]);
                        int read_b = (c.first == second_node ? phase[op_c][0] : phase[op_c][1]);
                        read_a ^= (op_a == 3);
                        read_b ^= (op_b == 3);
                        if (read_a == 1 && read_b == 1) {
                          allowed_op = op_c;
                          break;
                        }
                      }
                      if (allowed_op < 0)
                        throw std::logic_error("no allowed signed reconvergence consumer operator");
                      std::vector<int> common{-a.variable, -b.variable, -c.variable};
                      add_operator_mismatch(common, first_gate, op_a);
                      add_operator_mismatch(common, second_gate, op_b);
                      const auto& consumer_ops = operations_[static_cast<std::size_t>(consumer_gate)];
                      for (int bit = 0; bit < 2; ++bit) {
                        std::vector<int> clause = common;
                        const int variable = consumer_ops[static_cast<std::size_t>(bit)];
                        clause.push_back(truth_code[static_cast<std::size_t>(allowed_op)]
                                                    [static_cast<std::size_t>(bit)]
                                             ? variable : -variable);
                        add_clause(std::move(clause));
                      }
                      continue;
                    }
                    for (int op_c = 0; op_c < 4; ++op_c) {
                      // op 3 physically complements its product output.
                      int read_a = (c.first == first_node ? phase[op_c][0] : phase[op_c][1]);
                      int read_b = (c.first == second_node ? phase[op_c][0] : phase[op_c][1]);
                      read_a ^= (op_a == 3);
                      read_b ^= (op_b == 3);
                      // Each of the six Sol-reviewed rewrites strictly
                      // reduces unfolded formula gate occurrences.
                      if (same_shared_literal ? (read_a == 0 && read_b == 0)
                                              : (read_a == 0 || read_b == 0)) {
                        std::vector<int> clause{-a.variable, -b.variable, -c.variable};
                        add_operator_mismatch(clause, first_gate, op_a);
                        add_operator_mismatch(clause, second_gate, op_b);
                        if (same_shared_literal && options_.truth_table_operators) {
                          // Forbid this one consumer codeword with its first
                          // two bits; the odd-parity encoding makes that
                          // prefix unique among all four legal operators.
                          const auto& consumer_ops =
                              operations_[static_cast<std::size_t>(consumer_gate)];
                          for (int bit = 0; bit < 2; ++bit) {
                            const int variable = consumer_ops[static_cast<std::size_t>(bit)];
                            clause.push_back(truth_code[static_cast<std::size_t>(op_c)]
                                                        [static_cast<std::size_t>(bit)]
                                                 ? -variable : variable);
                          }
                        } else {
                          add_operator_mismatch(clause, consumer_gate, op_c);
                        }
                        add_clause(std::move(clause));
                      }
                    }
                  }
                }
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
    row_order_.push_back(row);
    std::vector<int> values;
    std::vector<std::array<int, 2>> arguments;
    if (options_.preallocate_simulation_variables) {
      values = simulation_variables_[static_cast<std::size_t>(row)];
      for (int variable : values) solver_.set_variable_active(variable, true);
      if (options_.factored_mux) {
        arguments = argument_variables_[static_cast<std::size_t>(row)];
        for (const auto& args : arguments)
          for (int variable : args) solver_.set_variable_active(variable, true);
      }
    } else {
      values.resize(static_cast<std::size_t>(budget_));
      for (int gate = 0; gate < budget_; ++gate)
        values[static_cast<std::size_t>(gate)] =
            new_variable({VarRole::TruthValue, gate, row});
      if (options_.factored_mux) {
        arguments.resize(static_cast<std::size_t>(budget_));
        for (int gate = 0; gate < budget_; ++gate)
          for (int side = 0; side < 2; ++side)
            arguments[static_cast<std::size_t>(gate)][static_cast<std::size_t>(side)] =
                new_variable({VarRole::GateArgument, gate, row});
      }
    }
    if (options_.factored_mux) {
      add_factored_row(row, values, arguments);
      finish_row();
      return;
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
    const bool target = truth_[static_cast<std::size_t>(row)] != 0;
    if (inverter_ == 0) {
      const bool normalized_target = target != fixed_output_phase_;
      add_clause({normalized_target ? output : -output});
    } else {
      if (target) {
        add_clause({output, inverter_});
        add_clause({-output, -inverter_});
      } else {
        add_clause({-output, inverter_});
        add_clause({output, -inverter_});
      }
    }
    finish_row();
  }

  void finish_row() {
    flush_clauses();
    cegar_clause_offsets_.push_back(clauses_.size());
    cegar_round_variables_.push_back(solver_.variable_count());
  }

  void add_factored_row(int row, const std::vector<int>& values,
                        const std::vector<std::array<int, 2>>& arguments) {
    for (int gate = 0; gate < budget_; ++gate) {
      const int lhs = arguments[static_cast<std::size_t>(gate)][0];
      const int rhs = arguments[static_cast<std::size_t>(gate)][1];
      const auto& pairs = pairs_[static_cast<std::size_t>(gate)];
      for (const PairSelector& pair : pairs) {
        const std::array<std::pair<int, int>, 2> inputs{{
            {pair.first, lhs}, {pair.second, rhs}}};
        for (const auto& input : inputs) {
          const int source = input.first;
          const int argument = input.second;
          if (source < n_) {
            const bool bit = ((row >> source) & 1) != 0;
            add_clause({-pair.variable, bit ? argument : -argument});
          } else {
            const int signal = values[static_cast<std::size_t>(source - n_)];
            add_clause({-pair.variable, -signal, argument});
            add_clause({-pair.variable, signal, -argument});
          }
        }
      }

      const int output = values[static_cast<std::size_t>(gate)];
      const auto& ops = operations_[static_cast<std::size_t>(gate)];
      for (int a = 0; a <= 1; ++a) {
        for (int b = 0; b <= 1; ++b) {
          std::vector<int> pattern{a ? -lhs : lhs, b ? -rhs : rhs};
          if (a == 0 && b == 0) {
            pattern.push_back(-output);
            add_clause(std::move(pattern));
            continue;
          }
          if (options_.truth_table_operators) {
            const int value = ops[static_cast<std::size_t>((a | (b << 1)) - 1)];
            std::vector<int> equal = pattern;
            equal.push_back(-value);
            equal.push_back(output);
            add_clause(equal);
            equal[equal.size() - 2] = value;
            equal.back() = -output;
            add_clause(std::move(equal));
          } else {
            for (int op = 0; op < 4; ++op) {
              std::vector<int> clause = pattern;
              clause.push_back(-ops[static_cast<std::size_t>(op)]);
              clause.push_back(op_value(op, a != 0, b != 0) ? output : -output);
              add_clause(std::move(clause));
            }
          }
        }
      }
    }

    const int output = values.back();
    const bool target = truth_[static_cast<std::size_t>(row)] != 0;
    if (inverter_ == 0) {
      const bool normalized_target = target != fixed_output_phase_;
      add_clause({normalized_target ? output : -output});
    } else if (target) {
      add_clause({output, inverter_});
      add_clause({-output, -inverter_});
    } else {
      add_clause({-output, inverter_});
      add_clause({output, -inverter_});
    }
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
    output_inverted = inverter_ == 0 ? fixed_output_phase_ : is_true(inverter_);
  }

  int n_;
  int budget_;
  const std::vector<std::uint8_t>& truth_;
  const std::vector<std::uint8_t>& care_;
  const AigOptions& options_;
  const std::vector<int>& topology_fence_;
  std::mt19937_64 rng_;
  Solver solver_;
  int next_variable_ = 0;
  int inverter_ = 0;
  bool fixed_output_phase_ = false;
  int cegar_iterations_ = 0;
  std::vector<std::vector<PairSelector>> pairs_;
  int first_gate_choices_excluded_ = 0;
  double first_gate_bounds_seconds_ = 0.0;
  std::vector<int> assumptions_;  // cube restriction; empty outside the cube split
  // One-hot selectors, or three truth bits in row order (last slot unused).
  std::vector<std::array<int, 4>> operations_;
  std::vector<int> gate_levels_;
  std::vector<int> node_levels_;
  std::unordered_set<int> row_set_;
  std::vector<int> row_order_;
  std::vector<int> counterexample_rows_;
  std::vector<int> replay_rows_;
  std::size_t replay_position_ = 0;
  std::vector<std::vector<int>> simulation_variables_;
  std::vector<std::vector<std::array<int, 2>>> argument_variables_;
  std::vector<std::size_t> cegar_clause_offsets_;
  std::vector<int> cegar_round_variables_;
  int base_clause_count_ = 0;
  int base_variable_count_ = 0;
  bool defer_certificate_ = false;
  bool native_cardinality_used_ = false;
  std::vector<std::vector<int>> clauses_;
  std::vector<std::vector<int>> pending_clauses_;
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

void merge_stats(Stats& a, const Stats& b);

void verify_portfolio_refutation(AigBudgetResult& result, bool use_lrup) {
  const auto begin = std::chrono::steady_clock::now();
  if (use_lrup) {
    std::istringstream proof(result.lrup);
    const auto check = check_lrup(result.cnf, proof);
    if (!check.ok || !check.refuted)
      throw std::runtime_error("portfolio LRUP proof failed at line " +
                               std::to_string(check.failed_line) + ": " + check.message);
  } else {
    const auto check = check_drup(result.cnf, result.drup);
    if (!check.ok || !check.refuted)
      throw std::runtime_error("portfolio DRUP proof failed at lemma " +
                               std::to_string(check.failed_lemma) + ": " + check.message);
  }
  result.worker_certificates_checked = 1;
  result.proof_check_seconds =
      std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
}

// Seed portfolio for one budget. Every worker runs the complete, sound search
// with its own CEGAR row seed, so whichever worker first returns SAT or UNSAT
// gives a valid verdict; the others are interrupted. Worker 0 keeps the base
// seed. The returned stats are the sum over all workers (total work).
AigBudgetResult solve_budget_portfolio(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int budget,
    const AigOptions& options, const std::vector<int>& seed_rows) {
  const int workers = options.portfolio_workers;
  std::mutex mutex;
  bool stop = false;
  int winner = -1;
  std::exception_ptr error;
  std::vector<SsvAigEncoding*> live;
  // SsvAigEncoding may keep references to its constructor arguments, so the
  // fence must outlive every worker (a temporary {} dangles).
  const std::vector<int> no_fence;
  std::vector<AigBudgetResult> results(static_cast<std::size_t>(workers));
  const auto stop_all = [&]() {  // caller holds mutex
    stop = true;
    for (SsvAigEncoding* encoding : live) encoding->interrupt();
  };
  const auto restart_for_worker = [](RestartPolicy baseline, int worker) {
    constexpr RestartPolicy policies[] = {
        RestartPolicy::Geometric, RestartPolicy::Luby, RestartPolicy::DynamicLbd};
    int baseline_index = 0;
    while (baseline_index < 3 && policies[baseline_index] != baseline) ++baseline_index;
    if (baseline_index == 3) return baseline;
    return policies[(baseline_index + worker) % 3];
  };
  std::vector<std::thread> threads;
  threads.reserve(static_cast<std::size_t>(workers));
  for (int worker = 0; worker < workers; ++worker) {
    threads.emplace_back([&, worker]() {
      try {
        AigOptions own = options;
        own.portfolio_workers = 1;
        own.seed = options.seed + 0x9E3779B97F4A7C15ULL * static_cast<std::uint64_t>(worker);
        if (own.diversify_portfolio_restarts)
          own.restart_policy = restart_for_worker(options.restart_policy, worker);
        SsvAigEncoding encoding(n, budget, truth, care, own, no_fence);
        struct Registration {
          std::mutex& mutex; std::vector<SsvAigEncoding*>& live; SsvAigEncoding* self;
          ~Registration() {
            std::lock_guard<std::mutex> lock(mutex);
            live.erase(std::find(live.begin(), live.end(), self));
          }
        };
        {
          std::lock_guard<std::mutex> lock(mutex);
          live.push_back(&encoding);
          if (stop) encoding.interrupt();
        }
        Registration registration{mutex, live, &encoding};
        AigBudgetResult result = encoding.run(seed_rows);
        if (own.verify_worker_proofs && result.status == AigStatus::Unsat)
          verify_portfolio_refutation(result, own.lrup_proof);
        std::lock_guard<std::mutex> lock(mutex);
        if (result.status != AigStatus::Unknown && winner < 0) {
          winner = worker;
          stop_all();
        }
        results[static_cast<std::size_t>(worker)] = std::move(result);
      } catch (...) {
        std::lock_guard<std::mutex> lock(mutex);
        if (!error) error = std::current_exception();
        stop_all();
      }
    });
  }
  for (std::thread& thread : threads) thread.join();
  if (error) std::rethrow_exception(error);
  AigBudgetResult out = std::move(results[static_cast<std::size_t>(winner >= 0 ? winner : 0)]);
  for (int worker = 0; worker < workers; ++worker)
    if (worker != (winner >= 0 ? winner : 0))
      merge_stats(out.stats, results[static_cast<std::size_t>(worker)].stats);
  return out;
}

// Automatic cube-worker policy: six generally; the measured hard-NPN4 screen
// selected 16 workers from budget 8 onward. Keep its narrow evidence scope
// linked in synsat/README.md.
constexpr int kAutoCubeWorkers = 6;
constexpr int kAutoHardNpn4CubeWorkers = 16;
constexpr int kAutoHardNpn4Budget = 8;
constexpr long long kMaxCubes = static_cast<long long>(kMaxCertificateCubes);

void append_unique(std::vector<int>& into, const std::vector<int>& rows) {
  for (int row : rows)
    if (std::find(into.begin(), into.end(), row) == into.end()) into.push_back(row);
}

// Joins the parts into one CNF and one DRUP proof of its refutation.
// Each CEGAR row has a private block of variables with fixed meanings within
// that row. Rename blocks to share identical rows across workers. The merged
// CNF is a subset of the full encoding up to renaming. After the parts' lemmas, the
// cube lemmas are folded one gate at a time: assuming selectors for gates
// 1..d-1, every lemma (-s0 v -s1 v ...) propagates -s0 for each selector of
// gate 0, and that gate's at-least-one clause conflicts, so the shorter clause
// is RUP. The last fold is the empty clause.
void assemble_cube_certificate(std::vector<CubeCertificatePart>& parts,
                               const std::vector<std::vector<int>>& selectors,
                               AigBudgetResult& out) {
  if (parts.empty()) throw std::logic_error("cube certificate: no parts");
  const CubeCertificatePart& first = parts.front();
  const int base_variables = first.base_variables;
  for (const auto& part : parts) {
    if (part.base_clauses != first.base_clauses || part.base_variables != base_variables ||
        static_cast<int>(part.cnf.size()) < part.base_clauses ||
        !std::equal(first.cnf.begin(), first.cnf.begin() + first.base_clauses, part.cnf.begin()))
      throw std::logic_error("cube certificate: threads built different base encodings");
  }
  out.cnf.assign(first.cnf.begin(), first.cnf.begin() + first.base_clauses);
  struct JoinedRow {
    int first_variable;
    int variable_count;
    std::size_t first_clause;
    std::size_t clause_count;
  };
  std::unordered_map<int, JoinedRow> rows;
  std::string proof;
  int max_variable = base_variables;
  for (auto& part : parts) {
    if (part.rows.size() != part.clause_ends.size() ||
        part.rows.size() != part.variable_ends.size())
      throw std::logic_error("cube certificate: missing simulation row metadata");
    std::vector<int> rename_row_variable;
    const auto rename = [&](int literal) {
      const int variable = std::abs(literal);
      if (variable <= base_variables) return literal;
      const auto offset = static_cast<std::size_t>(variable - base_variables - 1);
      if (offset >= rename_row_variable.size())
        throw std::logic_error("cube certificate: unknown simulation variable");
      const int renamed = rename_row_variable[offset];
      return literal > 0 ? renamed : -renamed;
    };
    int first_variable = base_variables + 1;
    std::size_t first_clause = static_cast<std::size_t>(part.base_clauses);
    for (std::size_t row = 0; row < part.rows.size(); ++row) {
      const int end_variable = part.variable_ends[row] + 1;
      const auto end_clause = part.clause_ends[row];
      if (end_variable < first_variable || end_clause < first_clause ||
          end_clause > part.cnf.size())
        throw std::logic_error("cube certificate: invalid simulation row boundaries");
      const int variable_count = end_variable - first_variable;
      const auto clause_count = end_clause - first_clause;
      const auto [entry, inserted] = rows.try_emplace(
          part.rows[row], JoinedRow{max_variable + 1, variable_count, out.cnf.size(), clause_count});
      const JoinedRow& joined = entry->second;
      if (joined.variable_count != variable_count || joined.clause_count != clause_count)
        throw std::logic_error("cube certificate: threads built different simulation rows");
      if (inserted) max_variable += variable_count;
      for (int j = 0; j < variable_count; ++j)
        rename_row_variable.push_back(joined.first_variable + j);
      for (std::size_t c = first_clause; c < end_clause; ++c) {
        auto& clause = part.cnf[c];
        for (int& literal : clause) literal = rename(literal);
        if (inserted) out.cnf.push_back(std::move(clause));
        else if (clause != out.cnf[joined.first_clause + c - first_clause])
          throw std::logic_error("cube certificate: threads built different simulation clauses");
      }
      first_variable = end_variable;
      first_clause = end_clause;
    }
    if (first_clause != part.cnf.size())
      throw std::logic_error("cube certificate: clauses outside the simulation rows");
    for (const auto& step : part.proof) {
      if (step.deletion) proof += "d ";
      for (int literal : step.literals) proof += std::to_string(rename(literal)) + ' ';
      proof += "0\n";
    }
    part.cnf.clear();
    part.proof.clear();
  }
  const int depth = static_cast<int>(selectors.size());
  for (int level = 1; level <= depth; ++level) {
    // Every combination of selectors for gates level..depth-1.
    std::vector<std::size_t> digit(static_cast<std::size_t>(depth), 0);
    while (true) {
      for (int g = level; g < depth; ++g)
        proof += std::to_string(-selectors[static_cast<std::size_t>(g)]
                                          [digit[static_cast<std::size_t>(g)]]) + ' ';
      proof += "0\n";
      int g = level;
      while (g < depth && ++digit[static_cast<std::size_t>(g)] ==
                              selectors[static_cast<std::size_t>(g)].size()) {
        digit[static_cast<std::size_t>(g)] = 0;
        ++g;
      }
      if (g >= depth) break;
    }
  }
  out.drup = std::move(proof);
  out.variables = max_variable;
  out.clauses = static_cast<int>(out.cnf.size());
}

// Cube split for one budget: one cube per fanin pair of the last gate, taken
// from a shared queue by cube_workers threads. SAT in any cube is a witness
// for the budget (the cube only adds an assumption); UNSAT needs every cube
// UNSAT, which is complete because the last gate selects at least one pair.
// Any UNKNOWN cube (conflict budget) leaves the budget UNKNOWN.
AigBudgetResult solve_budget_cubes(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int budget,
    const AigOptions& options, const std::vector<int>& seed_rows) {
  const std::vector<int> no_fence;  // outlives every encoding (held by reference)
  AigOptions own = options;
  own.cube_workers = 0;
  own.portfolio_workers = 1;
  // own.cube_workers = 0 below keeps every per-cube encoding on the plain path.
  // Lower the depth until the cube product fits kMaxCubes (depth-2 products
  // reach ~10^5 at 16 inputs); depth 1 always fits for supported sizes.
  int depth = std::max(1, options.cube_depth);
  long long count = 0;
  AigBudgetResult merged;  // stats and rows over all finished cubes
  merged.budget = budget;
  std::vector<std::vector<int>> selectors;
  CubeLrupCertificate lrup_certificate;
  {
    const SsvAigEncoding probe(n, budget, truth, care, own, no_fence);
    merged.first_gate_choices_excluded = probe.first_gate_choices_excluded();
    merged.first_gate_bounds_seconds = probe.first_gate_bounds_seconds();
    for (;; --depth) {
      count = probe.cube_count(depth, kMaxCubes);
      if (count <= kMaxCubes || depth == 1) break;
    }
    if (options.produce_proof) selectors = probe.cube_selectors(depth);
    if (options.lrup_proof) {
      lrup_certificate.base_clauses = probe.base_clause_count();
      lrup_certificate.base_variables = probe.base_variable_count();
      lrup_certificate.selectors = selectors;
    }
  }
  std::vector<CubeCertificatePart> certificate_parts;
  if (count > kMaxCubes)
    throw std::runtime_error("cube split: depth-1 cube count exceeds the limit");
  const int cubes = static_cast<int>(count);
  const int workers = std::max(1, std::min(options.cube_workers, cubes));
  std::mutex mutex;
  bool stop = false, unknown = false;
  int next_cube = 0;
  std::exception_ptr error;
  std::vector<SsvAigEncoding*> live;
  AigBudgetResult winner;
  bool have_winner = false;
  const auto stop_all = [&]() {  // caller holds mutex
    stop = true;
    for (SsvAigEncoding* encoding : live) encoding->interrupt();
  };
  // With CEGAR, a thread keeps one encoding across its cubes: learned clauses
  // and added rows are consequences of the uncubed formula, so they stay valid
  // when only the assumption changes, and run() skips rows already present.
  // Without CEGAR run() would re-add every row, so each cube gets a fresh encoding.
  const bool reuse = options.cegar && options.cube_reuse;
  struct Registration {
    std::mutex& mutex; std::vector<SsvAigEncoding*>& live; SsvAigEncoding* self;
    ~Registration() {
      std::lock_guard<std::mutex> lock(mutex);
      live.erase(std::find(live.begin(), live.end(), self));
    }
  };
  std::vector<std::thread> threads;
  for (int worker = 0; worker < workers; ++worker) {
    threads.emplace_back([&]() {
      try {
        std::unique_ptr<SsvAigEncoding> encoding;
        std::unique_ptr<Registration> registration;
        // Solver stats are cumulative per encoding: merge the last snapshot
        // once, when the encoding is retired.
        Stats latest{};
        std::vector<std::size_t> required_cubes;
        double own_check_seconds = 0.0;
        const auto retire = [&]() {
          if (!encoding) return;
          CubeCertificatePart part;
          CubeLrupPart lrup_part;
          const bool needs_check = !required_cubes.empty();
          const auto check_begin = needs_check ? std::chrono::steady_clock::now()
                                               : std::chrono::steady_clock::time_point{};
          if (own.lrup_proof && needs_check) {
            lrup_part = encoding->take_lrup_certificate(std::move(required_cubes));
            const auto required = cube_exclusions(selectors, lrup_part.cubes);
            const auto check = check_lrup_steps(lrup_part.cnf, lrup_part.proof, required);
            if (!check.ok)
              throw std::runtime_error("cube worker LRUP proof failed at step " +
                                       std::to_string(check.failed_line) + ": " + check.message);
          } else if (own.produce_proof && !own.lrup_proof) {
            part = encoding->take_certificate();
            if (needs_check) {
              const auto required = cube_exclusions(selectors, required_cubes);
              const auto check = check_drup_steps(part.cnf, part.proof, required);
              if (!check.ok)
                throw std::runtime_error("cube worker DRUP proof failed at lemma " +
                                         std::to_string(check.failed_lemma) + ": " + check.message);
            }
          }
          required_cubes.clear();
          double elapsed = 0.0;
          if (needs_check) {
            elapsed = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - check_begin).count();
            own_check_seconds += elapsed;
          }
          std::lock_guard<std::mutex> lock(mutex);
          merge_stats(merged.stats, latest);
          latest = Stats{};
          if (needs_check) {
            ++merged.worker_certificates_checked;
            merged.worker_check_sum_seconds += elapsed;
            merged.worker_check_max_seconds = std::max(merged.worker_check_max_seconds, own_check_seconds);
          }
          if (own.lrup_proof && needs_check)
            lrup_certificate.parts.push_back(std::move(lrup_part));
          else if (own.produce_proof && !own.lrup_proof)
            certificate_parts.push_back(std::move(part));
        };
        while (true) {
          int cube = 0;
          bool done;
          {
            std::lock_guard<std::mutex> lock(mutex);
            done = stop || next_cube >= cubes;
            if (!done) cube = next_cube++;
          }
          if (done) { retire(); return; }
          if (!encoding || !reuse) {
            retire();
            registration.reset();
            encoding = std::make_unique<SsvAigEncoding>(n, budget, truth, care, own, no_fence);
            if (own.produce_proof) encoding->defer_certificate();
            std::lock_guard<std::mutex> lock(mutex);
            merged.first_gate_bounds_seconds += encoding->first_gate_bounds_seconds();
            live.push_back(encoding.get());
            if (stop) encoding->interrupt();
            registration.reset(new Registration{mutex, live, encoding.get()});
          }
          encoding->restrict_to_cube(depth, cube);
          AigBudgetResult result = encoding->run(seed_rows);
          latest = result.stats;
          // Use the queue's cube ID, independently of the solver's assumptions.
          if ((own.verify_worker_proofs || own.lrup_proof) && result.status == AigStatus::Unsat)
            required_cubes.push_back(static_cast<std::size_t>(cube));
          std::lock_guard<std::mutex> lock(mutex);
          merged.rows_added = std::max(merged.rows_added, result.rows_added);
          merged.rows_reused = std::max(merged.rows_reused, result.rows_reused);
          merged.variables = std::max(merged.variables, result.variables);
          merged.clauses = std::max(merged.clauses, result.clauses);
          append_unique(merged.cegar_rows, result.cegar_rows);
          append_unique(merged.counterexample_rows, result.counterexample_rows);
          if (result.status == AigStatus::Sat && !have_winner) {
            winner = std::move(result);
            have_winner = true;
            stop_all();
          } else if (result.status == AigStatus::Unknown && !stop) {
            unknown = true;
          }
        }
      } catch (...) {
        std::lock_guard<std::mutex> lock(mutex);
        if (!error) error = std::current_exception();
        stop_all();
      }
    });
  }
  for (std::thread& thread : threads) thread.join();
  if (error) std::rethrow_exception(error);
  if (have_winner) {
    winner.stats = merged.stats;
    winner.first_gate_bounds_seconds = merged.first_gate_bounds_seconds;
    return winner;
  }
  merged.status = unknown ? AigStatus::Unknown : AigStatus::Unsat;
  if (merged.status == AigStatus::Unsat && options.produce_proof) {
    const auto begin = std::chrono::steady_clock::now();
    if (options.lrup_proof) {
      merged.covered_cubes = check_cube_coverage(lrup_certificate);
      merged.cube_coverage_check_seconds = std::chrono::duration<double>(
          std::chrono::steady_clock::now() - begin).count();
      merged.proof_check_seconds = merged.cube_coverage_check_seconds;
      if (options.retain_cube_lrup)
        merged.cube_lrup = std::make_shared<CubeLrupCertificate>(std::move(lrup_certificate));
    } else {
      assemble_cube_certificate(certificate_parts, selectors, merged);
      merged.cube_assembly_seconds = std::chrono::duration<double>(
          std::chrono::steady_clock::now() - begin).count();
    }
  }
  return merged;
}

AigBudgetResult solve_budget_internal(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int budget,
    const AigOptions& options, const std::vector<int>& topology_fence,
    const std::vector<int>& seed_rows = {}) {
  validate_tables(n, truth, care);
  if (budget <= 0) {
    throw std::invalid_argument("positive gate budget required; zero-gate functions are handled by minimum_aig");
  }
  if (options.lrup_proof && !options.produce_proof)
    throw std::invalid_argument("LRUP requires proof generation");
  if (options.verify_worker_proofs && !options.produce_proof)
    throw std::invalid_argument("worker proof checks require proof generation");
  if (options.diversify_portfolio_restarts &&
      (options.portfolio_workers < 2 || !topology_fence.empty()))
    throw std::invalid_argument(
        "restart diversification requires at least two seed-portfolio workers without a topology fence");
  // The cube split and the seed portfolio produce proofs (the cube split joins
  // its threads' refutations, the portfolio keeps the winner's) but not the
  // CEGAR CNF trace, so the automatic cube default steps aside for that. It also
  // stays out of the light and adaptive profiles, whose conflict budgets are
  // cumulative over one solver (a per-cube cap would multiply them).
  if (options.cube_workers < 0 && topology_fence.empty() && options.cegar &&
      !options.trace_cegar_cnf && !options.lrup_proof && options.portfolio_workers <= 1 &&
      options.search_profile == SearchProfile::Standard) {
    AigOptions automatic = options;
    automatic.cube_workers =
        (n == 4 && budget >= kAutoHardNpn4Budget)
            ? kAutoHardNpn4CubeWorkers
            : kAutoCubeWorkers;
    return solve_budget_cubes(n, truth, care, budget, automatic, seed_rows);
  }
  if (options.cube_workers >= 1 && topology_fence.empty()) {
    if (options.trace_cegar_cnf)
      throw std::invalid_argument("the cube split does not record the CEGAR CNF trace");
    if (options.portfolio_workers > 1)
      throw std::invalid_argument("choose either the seed portfolio or the cube split");
    return solve_budget_cubes(n, truth, care, budget, options, seed_rows);
  }
  if (options.portfolio_workers > 1 && topology_fence.empty()) {
    if (options.trace_cegar_cnf)
      throw std::invalid_argument("the seed portfolio does not record the CEGAR CNF trace");
    return solve_budget_portfolio(n, truth, care, budget, options, seed_rows);
  }
  SsvAigEncoding encoding(n, budget, truth, care, options, topology_fence);
  return encoding.run(seed_rows);
}

// Lightweight SAT attempt has fewer necessary constraints, not a weaker
// correctness standard. Its definitive result is valid; UNKNOWN triggers the
// configured full search. Never change the original options object.
AigOptions light_options(const AigOptions& source) {
  AigOptions o=source;
  o.cofactor_reader_caps=false;
  o.residual_frontier=false;
  o.recursive_gate_elimination=false;
  o.single_reader_constraints=false;
  o.signed_path_constraints=false;
  o.full_no_reapplication=false;
  return o;
}
void merge_stats(Stats& a,const Stats& b) {
  a.conflicts+=b.conflicts;
  a.decisions+=b.decisions;
  a.propagations+=b.propagations;
  a.restarts+=b.restarts;
  a.learned+=b.learned;
  a.deleted+=b.deleted;
  a.reason_uses+=b.reason_uses;
  a.watcher_blocker_hits+=b.watcher_blocker_hits;
  a.watcher_visits+=b.watcher_visits;
  a.watcher_clause_fetches+=b.watcher_clause_fetches;
  a.watcher_stale_entries+=b.watcher_stale_entries;
  a.watcher_relocations+=b.watcher_relocations;
  a.binary_visits+=b.binary_visits;
  a.binary_propagations+=b.binary_propagations;
  a.binary_conflicts+=b.binary_conflicts;
  a.learned_literals_before_minimization+=b.learned_literals_before_minimization;
  a.learned_literals_removed+=b.learned_literals_removed;
  a.garbage_collections+=b.garbage_collections;
  a.clauses_relocated+=b.clauses_relocated;
  a.watcher_clause_remaps+=b.watcher_clause_remaps;
  a.binary_clause_remaps+=b.binary_clause_remaps;
  a.long_clause_literal_scans+=b.long_clause_literal_scans;
  a.learned_lbd_updates+=b.learned_lbd_updates;
  a.subsumed_clauses+=b.subsumed_clauses;
  a.binary_clauses_simplified+=b.binary_clauses_simplified;
  a.search_ns+=b.search_ns;
  a.proof_record_ns+=b.proof_record_ns;
}
AigBudgetResult solve_profile(int n,const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care,int k,const AigOptions& options,
    const std::vector<int>& seed_rows = {}) {
  if(options.search_profile==SearchProfile::Standard)
    return solve_budget_internal(n,truth,care,k,options,{},seed_rows);
  AigOptions light=light_options(options);
  if(options.search_profile==SearchProfile::Light) {
    auto r=solve_budget_internal(n,truth,care,k,light,{},seed_rows);r.method="light-sat";return r;
  }
  light.conflict_budget=options.light_conflicts;
  if(options.conflict_budget) light.conflict_budget=std::min(light.conflict_budget,options.conflict_budget);
  if(!light.conflict_budget) throw std::invalid_argument("adaptive light conflict budget must be positive");
  auto begin=std::chrono::steady_clock::now();
  auto r=solve_budget_internal(n,truth,care,k,light,{},seed_rows);
  double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
  const auto stats=r.stats;
  bool fallback=r.status==AigStatus::Unknown;
  if(fallback) {
    AigOptions strong=options;
    if(strong.conflict_budget) {
      if(stats.conflicts>=strong.conflict_budget) fallback=false;
      else strong.conflict_budget-=stats.conflicts;
    }
    if(fallback) {
      std::vector<int> fallback_rows = seed_rows;
      fallback_rows.insert(fallback_rows.end(), r.counterexample_rows.begin(),
                           r.counterexample_rows.end());
      r=solve_budget_internal(n,truth,care,k,strong,{},fallback_rows);
      merge_stats(r.stats,stats);
    }
  }
  r.light_attempted=true;r.light_fallback=fallback;r.light_seconds=seconds;r.light_conflicts=stats.conflicts;
  r.method=fallback?"strong-fallback":"light-sat";
  return r;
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
  if (options.signed_reconvergence_no_reapplication) {
    throw std::invalid_argument(
        "signed reconvergence no-reapplication is valid only in increasing minimum_aig search");
  }
  return solve_budget_internal(n, truth, care, budget, options, {});
}

// A partial function extends to a monotone one iff no cared 1 lies below a
// cared 0. below[x] marks the rows x that are above some cared 1 (subset sums
// over the input bits, O(n 2^n)).
void require_monotone_extension(int n, const std::vector<std::uint8_t>& truth,
                                const std::vector<std::uint8_t>& care) {
  std::vector<std::uint8_t> above_one(care.size(), 0);
  for (std::size_t row = 0; row < care.size(); ++row)
    above_one[row] = care[row] && truth[row] ? 1 : 0;
  for (int bit = 0; bit < n; ++bit)
    for (std::size_t row = 0; row < care.size(); ++row)
      if ((row >> bit) & 1U) above_one[row] |= above_one[row ^ (std::size_t{1} << bit)];
  for (std::size_t row = 0; row < care.size(); ++row)
    if (care[row] && !truth[row] && above_one[row])
      throw std::invalid_argument("--monotone: the cared function has no monotone extension");
  // The default breaks (colex, operator order, all-steps-used, absorption) only
  // reorder gates or rewire AND-after-AND / OR-after-OR, which keeps a circuit
  // in the AND/OR basis, so they stay exact there. The opt-in rules and the
  // symmetry orders were proved for the full basis only.
}

void require_monotone_scope(const AigOptions& options) {
  if (options.constructive || !options.witness_cache.empty() || options.truth_table_operators ||
      options.signed_symmetry_order == 1 || options.symmetric_input_order == 1 ||
      options.prune_output_canalization || options.cofactor_reader_caps ||
      options.residual_frontier || options.recursive_gate_elimination ||
      options.single_reader_constraints || options.essential_input_coverage ||
      options.signed_path_constraints)
    throw std::invalid_argument(
        "--monotone combines only with the default breaks: no constructive witnesses, "
        "witness cache, truth-table operators, symmetry orders or opt-in pruning rules");
}

AigMinimumResult minimum_aig(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int start, int max_budget,
    const AigOptions& options, const AigBudgetCallback& on_budget) {
  validate_tables(n, truth, care);
  require_certified_symmetry_scope(options);
  if (options.monotone) {
    require_monotone_extension(n, truth, care);
    require_monotone_scope(options);
  }

  AigMinimumResult result;
  if (!options.math_certificate.empty()) {
    const auto target = pack_math_target(n, truth, care);
    std::istringstream certificate(options.math_certificate);
    result.certified_math_lower_bound = check_math_certificate(certificate, &target).lower;
  }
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
    for (int inv = 0; inv <= (options.monotone ? 0 : 1); ++inv) {
      if (matches_zero_gate(n, truth, care, false, 0, node, inv != 0)) {
        result.status = AigStatus::Sat;
        result.steps = 0;
        result.output_node = node;
        result.output_inverted = inv != 0;
        return result;
      }
    }
  }

  result.archived_bounds_enabled = options.trust_archived_bounds;
  if (options.complexity_bounds || options.trust_archived_bounds ||
      options.fanout_elimination_bound)
    result.mathematical_lower_bound = circuit_lower_bound(
        n, truth, care, options.trust_archived_bounds, options.fanout_elimination_bound);
  else  // always sound and cheap (see complexity_bounds.hpp)
    result.mathematical_lower_bound = read_set_lower_bound(n, truth, care);
  // Only the checked mathematical floor can replace individual DRUP
  // refutations. Heuristic/lookup floors are still reported.
  const int floor = options.produce_proof ? result.certified_math_lower_bound
      : std::max(result.mathematical_lower_bound, result.certified_math_lower_bound);
  const int first = std::max({1, start, floor});
  if (first > max_budget) {
    result.status = floor > max_budget && start <= max_budget
        ? AigStatus::Unsat : AigStatus::Unknown;
    return result;
  }
  ConstructiveResult candidate;
  if(options.constructive || !options.witness_cache.empty()) {
    auto begin=std::chrono::steady_clock::now();
    candidate=construct_aig(n,truth,care,max_budget,first,options);
    result.constructive_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
    result.constructive_attempts=candidate.attempts;
    if(candidate.found) {
      result.constructive_upper_bound=static_cast<int>(candidate.gates.size());
      result.constructive_method=candidate.method;
      if(result.constructive_upper_bound<first)
        throw std::logic_error("validated witness contradicts supplied lower bound");
      if(!satisfies_aig(n,truth,care,candidate.gates,candidate.output_node,candidate.output_inverted))
        throw std::logic_error("constructive witness failed AIG verification");
      max_budget=std::min(max_budget,result.constructive_upper_bound);
    }
  }
  std::vector<int> reusable_cegar_rows;
  std::unordered_set<int> reusable_row_set;
  for (int budget = first; budget <= max_budget; ++budget) {
    const auto begin = std::chrono::steady_clock::now();
    AigBudgetResult current;
    if(candidate.found && budget==result.constructive_upper_bound) {
      current.status=AigStatus::Sat;current.budget=budget;current.gates=std::move(candidate.gates);
      current.output_node=candidate.output_node;current.output_inverted=candidate.output_inverted;
      current.method=candidate.method;
    } else current=solve_profile(n,truth,care,budget,options,
        options.reuse_cegar_rows_across_budgets ? reusable_cegar_rows : std::vector<int>{});
    if (options.reuse_cegar_rows_across_budgets) {
      for (int row : current.counterexample_rows)
        if (reusable_row_set.insert(row).second) reusable_cegar_rows.push_back(row);
    }
    const double seconds = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - begin).count();
    result.budgets.push_back({current.status, current.budget,
                              current.rows_added, current.rows_reused, current.variables,
                              current.clauses, seconds, current.stats});
    if (on_budget) on_budget(current, seconds);
    if (current.status == AigStatus::Sat) {
      result.status = AigStatus::Sat;
      result.steps = budget;
      result.output_node = current.output_node;
      result.output_inverted = current.output_inverted;
      result.gates = std::move(current.gates);
      result.witness_method=current.method;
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

AigMinimumResult minimum_aig_topology_fences(
    int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int start, int max_budget,
    const AigOptions& options, const AigBudgetCallback& on_fence) {
  if (options.signed_reconvergence_no_reapplication)
    throw std::invalid_argument(
        "signed reconvergence no-reapplication is incompatible with topology-fence search");
  validate_tables(n, truth, care);
  require_certified_symmetry_scope(options);
  if (options.monotone) {
    require_monotone_extension(n, truth, care);
    require_monotone_scope(options);
  }
  if(options.constructive || !options.witness_cache.empty() || options.search_profile!=SearchProfile::Standard)
    throw std::invalid_argument("constructive/cache/search profiles are currently monolithic-only");
  if (options.topology_workers <= 0) {
    throw std::invalid_argument("topology worker count must be positive");
  }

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
    for (int inv = 0; inv <= (options.monotone ? 0 : 1); ++inv) {
      if (matches_zero_gate(n, truth, care, false, 0, node, inv != 0)) {
        result.status = AigStatus::Sat;
        result.steps = 0;
        result.output_node = node;
        result.output_inverted = inv != 0;
        return result;
      }
    }
  }

  result.archived_bounds_enabled = options.trust_archived_bounds;
  if (options.complexity_bounds || options.trust_archived_bounds ||
      options.fanout_elimination_bound)
    result.mathematical_lower_bound = circuit_lower_bound(
        n, truth, care, options.trust_archived_bounds, options.fanout_elimination_bound);
  else  // always sound and cheap (see complexity_bounds.hpp)
    result.mathematical_lower_bound = read_set_lower_bound(n, truth, care);
  const int first = std::max({1, start, result.mathematical_lower_bound});
  if (first > max_budget) {
    result.status = result.mathematical_lower_bound > max_budget && start <= max_budget
        ? AigStatus::Unsat : AigStatus::Unknown;
    return result;
  }
  std::vector<int> reusable_cegar_rows;
  std::unordered_set<int> reusable_row_set;
  for (int budget = first; budget <= max_budget; ++budget) {
    const auto budget_begin = std::chrono::steady_clock::now();
    std::vector<std::vector<int>> fences;
    visit_topology_fences(budget, [&](const std::vector<int>& fence) {
      fences.push_back(fence);
      return true;
    }, options.filter_impossible_fences);

    std::vector<AigBudgetResult> outcomes(fences.size());
    std::vector<double> fence_seconds(fences.size(), 0.0);
    std::vector<std::uint8_t> attempted_fences(fences.size(), 0);
    std::atomic_size_t next_fence{0};
    std::atomic_bool found_sat{false};
    const std::size_t worker_count = std::min<std::size_t>(
        static_cast<std::size_t>(options.topology_workers), fences.size());
    std::vector<std::thread> workers;
    workers.reserve(worker_count);
    std::exception_ptr worker_exception;
    std::mutex worker_exception_mutex;
    auto solve_fences = [&]() {
      try {
        while (!found_sat.load(std::memory_order_relaxed)) {
          const std::size_t index = next_fence.fetch_add(1, std::memory_order_relaxed);
          if (index >= fences.size()) return;
          if (found_sat.load(std::memory_order_relaxed)) return;

          const auto fence_begin = std::chrono::steady_clock::now();
          AigBudgetResult current = solve_budget_internal(
              n, truth, care, budget, options, fences[index],
              options.reuse_cegar_rows_across_budgets ? reusable_cegar_rows
                                                      : std::vector<int>{});
          fence_seconds[index] = std::chrono::duration<double>(
              std::chrono::steady_clock::now() - fence_begin).count();
          current.topology_fence = fences[index];
          if (current.status == AigStatus::Sat) {
            found_sat.store(true, std::memory_order_relaxed);
          }
          outcomes[index] = std::move(current);
          attempted_fences[index] = 1;
        }
      } catch (...) {
        {
          std::lock_guard<std::mutex> lock(worker_exception_mutex);
          if (!worker_exception) worker_exception = std::current_exception();
        }
        found_sat.store(true, std::memory_order_relaxed);
      }
    };

    try {
      for (std::size_t worker = 0; worker < worker_count; ++worker) {
        workers.emplace_back(solve_fences);
      }
    } catch (...) {
      found_sat.store(true, std::memory_order_relaxed);
      for (std::thread& worker : workers) {
        if (worker.joinable()) worker.join();
      }
      throw;
    }
    for (std::thread& worker : workers) worker.join();
    if (worker_exception) std::rethrow_exception(worker_exception);

    Stats total_stats;
    int total_rows = 0;
    int total_rows_reused = 0;
    int total_variables = 0;
    int total_clauses = 0;
    int attempted = 0;
    bool saw_unknown = false;
    AigBudgetResult winning_fence;
    for (std::size_t index = 0; index < fences.size(); ++index) {
      if (!attempted_fences[index]) continue;
      AigBudgetResult& current = outcomes[index];
      ++attempted;
      total_rows += current.rows_added;
      total_rows_reused += current.rows_reused;
      if (options.reuse_cegar_rows_across_budgets) {
        for (int row : current.counterexample_rows)
          if (reusable_row_set.insert(row).second) reusable_cegar_rows.push_back(row);
      }
      total_variables += current.variables;
      total_clauses += current.clauses;
      total_stats.conflicts += current.stats.conflicts;
      total_stats.decisions += current.stats.decisions;
      total_stats.propagations += current.stats.propagations;
      total_stats.restarts += current.stats.restarts;
      total_stats.learned += current.stats.learned;
      total_stats.deleted += current.stats.deleted;
      total_stats.reason_uses += current.stats.reason_uses;
      total_stats.watcher_blocker_hits += current.stats.watcher_blocker_hits;
      total_stats.watcher_visits += current.stats.watcher_visits;
      total_stats.watcher_clause_fetches += current.stats.watcher_clause_fetches;
      total_stats.watcher_stale_entries += current.stats.watcher_stale_entries;
      total_stats.watcher_relocations += current.stats.watcher_relocations;
      total_stats.binary_visits += current.stats.binary_visits;
      total_stats.binary_propagations += current.stats.binary_propagations;
      total_stats.binary_conflicts += current.stats.binary_conflicts;
      total_stats.learned_literals_before_minimization += current.stats.learned_literals_before_minimization;
      total_stats.learned_literals_removed += current.stats.learned_literals_removed;
      total_stats.garbage_collections += current.stats.garbage_collections;
      total_stats.clauses_relocated += current.stats.clauses_relocated;
      total_stats.watcher_clause_remaps += current.stats.watcher_clause_remaps;
      total_stats.binary_clause_remaps += current.stats.binary_clause_remaps;
      total_stats.long_clause_literal_scans += current.stats.long_clause_literal_scans;
      total_stats.learned_lbd_updates += current.stats.learned_lbd_updates;
      total_stats.subsumed_clauses += current.stats.subsumed_clauses;
      total_stats.binary_clauses_simplified += current.stats.binary_clauses_simplified;
      if (on_fence) on_fence(current, fence_seconds[index]);

      if (current.status == AigStatus::Sat) {
        winning_fence = std::move(current);
      }
      if (current.status == AigStatus::Unknown) saw_unknown = true;
    }

    const double total_seconds = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - budget_begin).count();
    const AigStatus budget_status = winning_fence.status == AigStatus::Sat
        ? AigStatus::Sat
        : (saw_unknown ? AigStatus::Unknown : AigStatus::Unsat);
    result.budgets.push_back({budget_status, budget, total_rows, total_rows_reused,
                              total_variables, total_clauses, total_seconds,
                              total_stats, attempted,
                              static_cast<int>(worker_count)});

    if (budget_status == AigStatus::Sat) {
      result.status = AigStatus::Sat;
      result.steps = budget;
      result.output_node = winning_fence.output_node;
      result.output_inverted = winning_fence.output_inverted;
      result.gates = std::move(winning_fence.gates);
      result.topology_fence = std::move(winning_fence.topology_fence);
      return result;
    }
    if (budget_status == AigStatus::Unknown) {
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
  if (n <= 6) {
    const std::uint64_t valid = rows == 64 ? UINT64_MAX
                                           : ((std::uint64_t{1} << rows) - 1);
    std::vector<std::uint64_t> packed(static_cast<std::size_t>(n) + gates.size(), 0);
    for (int input = 0; input < n; ++input) {
      std::uint64_t bits = 0;
      for (std::size_t row = 0; row < rows; ++row)
        if ((row >> input) & 1U) bits |= (std::uint64_t{1} << row);
      packed[static_cast<std::size_t>(input)] = bits;
    }
    for (std::size_t index = 0; index < gates.size(); ++index) {
      const AigGate& gate = gates[index];
      const int node = n + static_cast<int>(index);
      if (gate.fanin0 < 0 || gate.fanin1 < 0 || gate.fanin0 >= node ||
          gate.fanin1 >= node || gate.truth_table < 0 || gate.truth_table > 15)
        throw std::invalid_argument("malformed AIG gate");
      const std::uint64_t a = packed[static_cast<std::size_t>(gate.fanin0)];
      const std::uint64_t b = packed[static_cast<std::size_t>(gate.fanin1)];
      std::uint64_t value = 0;
      if (gate.truth_table & 1) value |= ~a & ~b;
      if (gate.truth_table & 2) value |= a & ~b;
      if (gate.truth_table & 4) value |= ~a & b;
      if (gate.truth_table & 8) value |= a & b;
      packed[static_cast<std::size_t>(node)] = value & valid;
    }
    if (output_node < 0 ||
        static_cast<std::size_t>(output_node) >= packed.size())
      throw std::invalid_argument("output node is outside the circuit");
    std::uint64_t output_bits = packed[static_cast<std::size_t>(output_node)];
    if (output_inverted) output_bits = (~output_bits) & valid;
    std::vector<std::uint8_t> output(rows, 0);
    for (std::size_t row = 0; row < rows; ++row)
      output[row] = static_cast<std::uint8_t>((output_bits >> row) & 1U);
    return output;
  }
  // n > 6: the same bit-parallel evaluation over 2^(n-6) 64-row words, one
  // flat node-major buffer. Row r lives in word r >> 6, bit r & 63. Inputs
  // below 6 repeat a fixed in-word pattern; input i >= 6 is constant across a
  // word and equals bit (i - 6) of the word index. The previous scalar loop
  // allocated a value vector per row and did 64x the work.
  constexpr std::uint64_t kInputPattern[6] = {
      0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL,
      0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
  const std::size_t words = rows >> 6;
  const std::size_t node_count = static_cast<std::size_t>(n) + gates.size();
  std::vector<std::uint64_t> packed(node_count * words, 0);
  for (int input = 0; input < n; ++input) {
    std::uint64_t* row_words = packed.data() + static_cast<std::size_t>(input) * words;
    for (std::size_t word = 0; word < words; ++word)
      row_words[word] = input < 6 ? kInputPattern[input]
                                  : (((word >> (input - 6)) & 1U) ? UINT64_MAX : 0);
  }
  for (std::size_t index = 0; index < gates.size(); ++index) {
    const AigGate& gate = gates[index];
    const int node = n + static_cast<int>(index);
    if (gate.fanin0 < 0 || gate.fanin1 < 0 || gate.fanin0 >= node ||
        gate.fanin1 >= node || gate.truth_table < 0 || gate.truth_table > 15)
      throw std::invalid_argument("malformed AIG gate");
    const std::uint64_t* a = packed.data() + static_cast<std::size_t>(gate.fanin0) * words;
    const std::uint64_t* b = packed.data() + static_cast<std::size_t>(gate.fanin1) * words;
    std::uint64_t* out = packed.data() + static_cast<std::size_t>(node) * words;
    // Minterm masks: bit k of the gate table is f(a, b) at a = k & 1, b = k >> 1.
    const std::uint64_t m0 = (gate.truth_table & 1) ? UINT64_MAX : 0;
    const std::uint64_t m1 = (gate.truth_table & 2) ? UINT64_MAX : 0;
    const std::uint64_t m2 = (gate.truth_table & 4) ? UINT64_MAX : 0;
    const std::uint64_t m3 = (gate.truth_table & 8) ? UINT64_MAX : 0;
    for (std::size_t word = 0; word < words; ++word) {
      const std::uint64_t x = a[word];
      const std::uint64_t y = b[word];
      out[word] = (m0 & ~x & ~y) | (m1 & x & ~y) | (m2 & ~x & y) | (m3 & x & y);
    }
  }
  // Checked after the gates so malformed gates report first, as before.
  if (output_node < 0 || static_cast<std::size_t>(output_node) >= node_count)
    throw std::invalid_argument("output node is outside the circuit");
  const std::uint64_t* result = packed.data() + static_cast<std::size_t>(output_node) * words;
  const std::uint64_t flip = output_inverted ? UINT64_MAX : 0;
  std::vector<std::uint8_t> output(rows, 0);
  for (std::size_t row = 0; row < rows; ++row)
    output[row] = static_cast<std::uint8_t>(((result[row >> 6] ^ flip) >> (row & 63)) & 1U);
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

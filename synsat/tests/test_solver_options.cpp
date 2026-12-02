#include "cube_certificate.hpp"
#include "drup_check.hpp"
#include "lrup_check.hpp"
#include "synsat.hpp"
#include "synthesis.hpp"

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <sstream>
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

int main() try {
  {
    // Exhaustively validate the six scalar signed-product rewrites.
    const auto product = [](int shared_phase, int side_phase, bool x, bool y) {
      return (shared_phase ? !x : x) && (side_phase ? !y : y);
    };
    for (int opposite = 0; opposite < 2; ++opposite)
      for (int phase_a = 0; phase_a < 2; ++phase_a)
        for (int phase_bside = 0; phase_bside < 2; ++phase_bside)
          for (int phase_aside = 0; phase_aside < 2; ++phase_aside)
            for (int consumer = 0; consumer < 4; ++consumer) {
              const int ra = consumer & 1, rb = (consumer >> 1) & 1;
              const bool same_shared_literal = opposite == 0;
              if (same_shared_literal ? (ra != 0 || rb != 0) : (ra && rb)) continue;
              const int phase_b = phase_a ^ opposite;
              for (int assignment = 0; assignment < 8; ++assignment) {
                const bool x = assignment & 1, a = assignment & 2, b = assignment & 4;
                const bool g = product(phase_a, phase_aside, x, a);
                const bool h = product(phase_b, phase_bside, x, b);
                const bool lhs = (ra ? !g : g) && (rb ? !h : h);
                bool rhs = false;
                if (same_shared_literal) {
                  rhs = g && (phase_bside ? !b : b);
                } else if (!ra && !rb) {
                  rhs = false;
                } else if (!ra) {
                  rhs = g;
                } else {
                  rhs = h;
                }
                require(lhs == rhs, "signed reconvergence scalar rewrite changed truth table");
              }
            }
  }
  {
    // The truth-table operator encoding has four odd-parity codewords. For
    // each requested consumer, forcing its first two bits must select that
    // operator uniquely and leave the third bit determined by parity.
    constexpr int code[4][3] = {{0, 0, 1}, {1, 0, 0}, {0, 1, 0}, {1, 1, 1}};
    for (int wanted = 0; wanted < 4; ++wanted) {
      require((code[wanted][0] ^ code[wanted][1] ^ code[wanted][2]) == 1,
              "truth-table operator codeword must satisfy odd parity");
      for (int candidate = 0; candidate < 4; ++candidate) {
        const bool matches_forced_bits = code[candidate][0] == code[wanted][0] &&
                                         code[candidate][1] == code[wanted][1];
        require(matches_forced_bits == (candidate == wanted),
                "two operator bits must uniquely select the allowed codeword");
        const bool two_bit_exclusion = code[candidate][0] != code[wanted][0] ||
                                       code[candidate][1] != code[wanted][1];
        require(two_bit_exclusion == (candidate != wanted),
                "two-bit mismatch must exclude exactly one legal operator codeword");
      }
    }
  }
  {
    std::vector<std::uint8_t> truth(8), care(8, 1);
    for (int row = 0; row < 8; ++row)
      truth[row] = (row ^ (row >> 1) ^ (row >> 2)) & 1;
    synsat::AigOptions options;
    options.signed_reconvergence_no_reapplication = true;
    options.cegar = false;
    options.cube_workers = 0;
    const auto minimum = synsat::minimum_aig(3, truth, care, 0, 6, options);
    require(minimum.status == synsat::AigStatus::Sat,
            "signed reconvergence must preserve increasing-minimum synthesis");
    bool rejected = false;
    try { (void)synsat::solve_aig_minimum_budget(3, truth, care, 5, options); }
    catch (const std::invalid_argument&) { rejected = true; }
    require(rejected, "signed reconvergence must reject fixed-budget synthesis");
    options.truth_table_operators = true;
    const auto truth_ops = synsat::minimum_aig(3, truth, care, 0, 6, options);
    require(truth_ops.status == synsat::AigStatus::Sat,
            "signed reconvergence must preserve truth-table operator synthesis");
  }
  {
    const std::vector<std::uint8_t> xor2{0, 1, 1, 0};
    const std::vector<std::uint8_t> care(4, 1);
    synsat::AigOptions options;
    options.cegar = false;
    options.cube_workers = 0;
    options.portfolio_workers = 3;
    options.diversify_portfolio_restarts = true;
    const auto diversified = synsat::minimum_aig(2, xor2, care, 0, 3, options);
    require(diversified.status == synsat::AigStatus::Sat && diversified.steps == 3,
            "restart-diverse seed portfolio must preserve the XOR2 minimum");
    options.portfolio_workers = 1;
    bool rejected = false;
    try { (void)synsat::solve_aig_minimum_budget(2, xor2, care, 2, options); }
    catch (const std::invalid_argument&) { rejected = true; }
    require(rejected, "restart diversification must reject a single-worker portfolio");

  }
  {
    const std::vector<std::vector<int>> cnf{{-1, 2}, {-1, -2}, {4}};
    Solver solver;
    solver.enable_lrup();
    for (const auto& clause : cnf) solver.add_clause(clause);
    require(solver.solve({1, -2, 9}) == Result::Unsat,
            "conflict before the full assumption tuple should refute that tuple");
    require(solver.solve({-1}) == Result::Sat, "assumption conflict must preserve SAT at the root");
    require(solver.solve({-4, 0, -4}) == Result::Unsat,
            "a root implication should refute the opposite assumption");
    require(solver.solve({-1, 7, -7}) == Result::Unsat,
            "opposite assumptions should refute their tuple");
    std::ostringstream output;
    solver.write_lrup(output);
    std::istringstream proof(output.str());
    const auto check = synsat::check_lrup(cnf, proof, {{-1, 2, -9}, {4}, {1, -7, 7}});
    require(check.ok && !check.refuted, "the checked exclusions should leave the base CNF SAT");
    std::istringstream missing(output.str());
    require(!synsat::check_lrup(cnf, missing, {{-4}}).ok,
            "a checked LRUP log must contain the requested exclusion");
  }
  {
    // Unit propagation on the assumption succeeds until search learns a clause.
    const std::vector<std::vector<int>> cnf{
        {-1, 2, 3}, {-1, 2, -3}, {-1, -2, 3}, {-1, -2, -3}};
    Solver solver;
    solver.enable_lrup();
    for (const auto& clause : cnf) solver.add_clause(clause);
    require(solver.solve({1}) == Result::Unsat && solver.stats().learned > 0,
            "LRUP should record learning during an assumption solve");
    std::ostringstream output;
    solver.write_lrup(output);
    std::istringstream proof(output.str());
    require(synsat::check_lrup(cnf, proof, {{-1}}).ok,
            "the learned proof must exclude the assumption from the base formula");
    require(solver.solve({-1}) == Result::Sat, "learned clauses must remain valid across cubes");
  }
  {
    // Learn after the initial input, then add clauses that simplify against
    // the learned root unit. Input IDs must still match the final CNF order.
    const std::vector<std::vector<int>> cnf{{-1, 2}, {-1, -2}, {3, -3}, {1, 4, 4}, {-4}, {5}};
    Solver solver;
    solver.enable_lrup();
    for (std::size_t i = 0; i < 3; ++i) solver.add_clause(cnf[i]);
    require(solver.solve() == Result::Sat && solver.stats().learned > 0,
            "incremental LRUP fixture should learn its root unit");
    for (std::size_t i = 3; i < cnf.size(); ++i) solver.add_clause(cnf[i]);
    require(solver.solve() == Result::Unsat, "incremental LRUP fixture should refute");
    std::ostringstream output;
    solver.write_lrup(output);
    std::istringstream proof(output.str());
    const auto check = synsat::check_lrup(cnf, proof);
    require(check.ok && check.refuted, "incremental LRUP proof must check");
  }
  {
    const std::vector<std::vector<int>> cnf{{1}, {-1, 2}, {-2}};
    std::istringstream good("4 0 1 2 3 0\n");
    require(synsat::check_lrup(cnf, good).refuted, "ordered LRUP chain must refute");
    for (const char* text : {"4 0 2 1 3 0\n", "4 0 1 2 4 0\n", "4 0 1 2 0\n",
                             "3 d 2 0\n4 0 1 2 3 0\n", "4 0 1 2 3 0 extra\n"}) {
      std::istringstream bad(text);
      require(!synsat::check_lrup(cnf, bad).ok, "checker must reject invalid LRUP chains");
    }
    std::istringstream sparse("900000000 0 1 2 0\n");
    const auto sparse_check = synsat::check_lrup({{2000000000}, {-2000000000}}, sparse);
    require(sparse_check.ok && sparse_check.refuted, "LRUP should accept sparse IDs");
  }
  {
    const std::vector<std::uint8_t> parity{0, 1, 1, 0, 1, 0, 0, 1};
    const std::vector<std::uint8_t> care(8, 1);
    synsat::AigOptions options;
    options.produce_proof = true;
    options.lrup_proof = true;
    options.reduce_interval = 4;
    const auto budget = synsat::solve_aig_minimum_budget(3, parity, care, 5, options);
    require(budget.status == synsat::AigStatus::Unsat && !budget.counterexample_rows.empty() &&
                budget.stats.garbage_collections > 0 && budget.stats.learned_literals_removed > 0,
            "LRUP fixture should refine the CNF, minimize clauses and compact the solver");
    std::istringstream proof(budget.lrup);
    const auto check = synsat::check_lrup(budget.cnf, proof);
    require(check.ok && check.refuted && check.deletions > 0,
            "LRUP must preserve references through minimization and deletion");
  }
  {
    const std::vector<std::vector<int>> cnf{{1, 2}, {1, 2}, {1, -2}, {-1, 3}, {-1, -3}};
    const auto proof = synsat::check_drup(cnf, "d 2 1 0\n1 0\n0\n");
    require(proof.ok && proof.refuted && proof.deletions == 1,
            "deleting one duplicate must keep the other live");
    const auto rejected = synsat::check_drup(cnf, "d 2 1 0\nd 1 2 0\nd 1 2 0\n1 0\n0\n");
    require(!rejected.ok && rejected.deletions == 2 && rejected.failed_lemma == 1,
            "stale watches must ignore both deleted clauses and an absent key");
  }
  {
    const std::vector<std::vector<int>> cnf{{1, 2}, {1, -2}};
    const std::vector<synsat::DrupStep> checked{{{1}, false}};
    require(synsat::check_drup_steps(cnf, checked, {{1}}).ok,
            "worker proof must check its cube exclusion");
    require(!synsat::check_drup_steps(cnf, checked, {{1}, {2}}).ok,
            "valid lemmas alone must not certify a missing cube");
    require(!synsat::check_drup_steps(cnf, {{{2}, false}}, {{2}}).ok,
            "an exclusion must be RUP before it counts");
    require(!synsat::check_drup_steps(cnf, {{{1}, true}}, {{1}}).ok,
            "a deletion must not count as a cube exclusion");
    require(synsat::check_drup_steps({{1}, {-1}}, {{{}, false}}, {{2}}).ok,
            "a checked empty clause must cover every cube");
  }
  {
    Solver solver;
    solver.set_proof_enabled(true);
    bool rejected = false;
    try {
      solver.solve({std::numeric_limits<int>::min()});
    } catch (const std::invalid_argument&) {
      rejected = true;
    }
    require(rejected, "out-of-range assumptions must be rejected before negation");
    require(solver.solve({1, -1}) == Result::Unsat,
            "contradictory assumptions should be UNSAT");
    const auto proof = synsat::check_drup({}, solver.drup_proof());
    require(proof.ok && !proof.refuted,
            "a tautological assumption lemma should check without refuting the formula");
    require(!synsat::check_drup({}, solver.drup_proof() + "0\n").ok,
            "a tautology cannot justify an empty clause");
  }
  {
    std::vector<std::uint8_t> truth(8), care(8, 1);
    for (int row = 0; row < 8; ++row)
      truth[row] = (row ^ (row >> 1) ^ (row >> 2)) & 1;
    synsat::AigOptions options;
    options.produce_proof = true;
    options.verify_worker_proofs = true;
    options.cegar = false;
    options.cube_workers = 0;
    const auto full = synsat::solve_aig_minimum_budget(3, truth, care, 5, options);
    require(full.status == synsat::AigStatus::Unsat, "XOR3 requires more than five gates");
    options.cube_workers = 4;
    options.cube_depth = 2;
    const auto merged = synsat::solve_aig_minimum_budget(3, truth, care, 5, options);
    require(merged.status == synsat::AigStatus::Unsat, "cube split must refute XOR3 at five gates");
    require(merged.cnf == full.cnf && merged.variables == full.variables,
            "all-row cube workers should export a single copy of the full CNF");
    require(merged.worker_certificates_checked == 315,
            "each fresh cube solver must check its own proof");
    const auto check = synsat::check_drup(merged.cnf, merged.drup);
    require(check.ok && check.refuted, "shared-row cube proof should check");
    options.cegar = true;
    options.preallocate_simulation_variables = false;
    options.factored_mux = true;
    options.clause_insertion_order = synsat::ClauseInsertionOrder::Lexicographic;
    const auto dynamic = synsat::solve_aig_minimum_budget(3, truth, care, 5, options);
    require(dynamic.status == synsat::AigStatus::Unsat, "dynamic cube split must refute XOR3");
    require(dynamic.worker_certificates_checked > 0 &&
                dynamic.worker_certificates_checked <= options.cube_workers,
            "each reused solver should check one log for all its exclusions");
    const auto dynamic_check = synsat::check_drup(dynamic.cnf, dynamic.drup);
    require(dynamic_check.ok && dynamic_check.refuted, "dynamic shared-row cube proof should check");
    options.cube_workers = 0;
    options.portfolio_workers = 3;
    options.lrup_proof = true;
    const auto portfolio = synsat::solve_aig_minimum_budget(3, truth, care, 5, options);
    require(portfolio.status == synsat::AigStatus::Unsat &&
                portfolio.worker_certificates_checked == 1 && portfolio.proof_check_seconds >= 0.0,
            "the portfolio's winning proof should be checked before the result is returned");
    options.portfolio_workers = 1;
    options.cube_workers = 4;
    options.retain_cube_lrup = true;
    const auto cube_lrup = synsat::solve_aig_minimum_budget(3, truth, care, 5, options);
    require(cube_lrup.status == synsat::AigStatus::Unsat && cube_lrup.covered_cubes == 315 &&
                cube_lrup.cube_lrup && cube_lrup.worker_certificates_checked > 0 &&
                cube_lrup.cube_assembly_seconds == 0.0 && cube_lrup.drup.empty(),
            "worker LRUP logs and coverage must certify all cubes without a joined proof");
    std::ostringstream cube_text;
    synsat::write_cube_lrup(cube_text, *cube_lrup.cube_lrup);
    std::istringstream package(cube_text.str());
    require(synsat::check_cube_lrup(package) == 315, "the exported cube package must replay");
  }
  {
    synsat::CubeLrupCertificate certificate;
    certificate.base_clauses = 1;
    certificate.base_variables = 2;
    certificate.selectors = {{1, 2}};
    certificate.parts = {{{{1, 2}, {-1}}, {}, {0}}, {{{1, 2}, {-2}}, {}, {1}}};
    require(synsat::check_cube_coverage(certificate) == 2, "coverage must use the base clause");
    const auto reject_coverage = [&]() {
      try {
        synsat::check_cube_coverage(certificate);
      } catch (const std::invalid_argument&) {
        return;
      }
      throw std::runtime_error("invalid cube coverage was accepted");
    };
    certificate.parts[1].cubes = {0};
    reject_coverage();
    certificate.parts[1].cubes = {1};
    certificate.parts[1].cnf[0] = {1, -2};
    reject_coverage();
    certificate.parts[1].cnf[0] = {1, 2};
    certificate.selectors = {{1}};
    reject_coverage();
  }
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
} catch (const std::exception& error) {
  std::cerr << error.what() << '\n';
  return 1;
}

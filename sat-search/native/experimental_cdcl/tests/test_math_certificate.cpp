#include "complexity_bounds.hpp"
#include "drup_check.hpp"
#include "enumerated_bounds4.hpp"
#include "math_certificate.hpp"
#include "math_certificate_store.hpp"
#include "synthesis.hpp"

#include <algorithm>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using Bytes = std::vector<std::uint8_t>;
constexpr char header[] = "SYNSAT-AIG-BOUND-1\n";

void require(bool condition, const char* message) {
  if (!condition) throw std::runtime_error(message);
}

std::string generate(int n, const Bytes& truth, const Bytes& care) {
  std::ostringstream text;
  synsat::write_math_certificate(text, n, truth, care);
  return text.str();
}

int check(const std::string& text, const synsat::MathTarget* expected = nullptr) {
  std::istringstream input(text);
  return synsat::check_math_certificate(input, expected).lower;
}

void reject(const std::string& text, const synsat::MathTarget* expected = nullptr) {
  try {
    (void)check(text, expected);
  } catch (const std::invalid_argument&) {
    return;
  }
  throw std::runtime_error("invalid certificate was accepted");
}

}  // namespace

int main() {
  // Every ternary truth table (uncared / cared zero / cared one).
  Bytes truth(8), care(8);
  for (int code = 0; code < 6561; ++code) {
    int remaining = code;
    for (int row = 0; row < 8; ++row) {
      care[row] = remaining % 3 != 0;
      truth[row] = remaining % 3 == 2;
      remaining /= 3;
    }
    const auto target = synsat::pack_math_target(3, truth, care);
    const int lower = check(generate(3, truth, care), &target);
    const int exact = synsat::circuit_lower_bound(3, truth, care);
    require(lower == exact, "certified bound disagrees with the three-input exact table");
    if (exact < 6)
      reject(std::string(header) + "3 " + std::to_string(target.truth) + " " +
             std::to_string(target.care) + " small " + std::to_string(exact + 1) + "\nroot 0\n");
  }

  // Generate partial specifications from known signed fanin-two circuits.
  std::mt19937 rng(4593);
  for (int n = 4; n <= 6; ++n) {
    for (int trial = 0; trial < 100; ++trial) {
      std::vector<std::uint64_t> wires;
      const int rows = 1 << n;
      for (int i = 0; i < n; ++i) {
        std::uint64_t column = 0;
        for (int row = 0; row < rows; ++row)
          if ((row >> i) & 1) column |= std::uint64_t{1} << row;
        wires.push_back(column);
      }
      const int gates = 1 + rng() % 10;
      for (int k = 0; k < gates; ++k) {
        auto a = wires[rng() % wires.size()];
        auto b = wires[rng() % wires.size()];
        if (rng() % 2) a = ~a;
        if (rng() % 2) b = ~b;
        wires.push_back(a & b);
      }
      Bytes t(rows), c(rows);
      for (int row = 0; row < rows; ++row) {
        t[row] = (wires.back() >> row) & 1;
        c[row] = rng() % 3 != 0;
      }
      const auto target = synsat::pack_math_target(n, t, c);
      require(check(generate(n, t, c), &target) <= gates,
              "certificate exceeds a known partial-function circuit size");
    }
  }

  const std::string prefix(header);
  for (unsigned id = 0; id < synsat::detail::enumerated_bounds4.size(); ++id) {
    const int known = synsat::detail::enumerated_bounds4[id];
    const int expected = std::min(known, synsat::certified_four_input_cap);
    require(synsat::independent_four_input_lower_bound({4, id << 1, 0xffff}) == expected,
            "independent enumerator disagrees on a four-input function");
  }
  require(check(prefix + "4 27030 65535 small4 5\nroot 0\n") == 5,
          "valid four-input leaf must check");
  reject(prefix + "4 43690 65535 small4 1\nroot 0\n");
  reject(prefix + "4 8 15 small4 2\nroot 0\n");
  reject(prefix + "4 27030 65535 small4 6\nroot 0\n");
  reject(prefix + "3 150 255 small4 3\nroot 0\n");
  const synsat::MathTarget and2{2, 8, 15};
  const std::array<synsat::MathBound, 2> restrictions{{{{1, 0, 3}, 0}, {{1, 2, 3}, 0}}};
  require(synsat::checked_first_gate_floor(and2, 0, 1, 8, restrictions, restrictions) == 1 &&
          synsat::checked_first_gate_floor(and2, 0, 1, 14, restrictions, restrictions) == 2,
          "conditional first gate must distinguish a wrong controlling value");
  try {
    synsat::checked_first_gate_floor(and2, 0, 1, 8, {restrictions[1], restrictions[0]}, restrictions);
    throw std::runtime_error("first-gate checking accepted mismatched cofactors");
  } catch (const std::invalid_argument&) {
  }
  Bytes four_truth(16), four_care(16, 1);
  for (int row = 0; row < 16; ++row) four_truth[row] = (0xba3f >> row) & 1;
  std::ostringstream four_certificate;
  synsat::write_math_certificate(four_certificate, 4, four_truth, four_care, true);
  require(check(generate(4, four_truth, four_care)) == 4 &&
          check(four_certificate.str()) == 5 &&
          four_certificate.str().find(" small4 5\n") != std::string::npos,
          "four-input enumeration must strengthen the generated proof");
  require(check(prefix + "2 8 15 nonliteral\n2 8 15 read 2\n2 8 15 max 0 1\nroot 2\n") == 1,
          "valid read-set and composition rules must check");
  reject(prefix + "3 170 255 read 2\nroot 0\n");
  reject(prefix + "2 8 15 small 3\nroot 0\n");
  reject(prefix + "2 8 15 max 0 0\nroot 0\n");
  reject(prefix + "2 8 15 nonliteral\n2 1 15 trivial\n2 8 15 max 0 1\nroot 2\n");
  reject(prefix + "1 0 3 trivial\n1 2 3 trivial\n2 8 15 eliminate 3 2 1 0\nroot 2\n");
  reject(prefix + "1 0 3 trivial\n1 2 3 trivial\n2 8 15 fanout 3 1 0\nroot 2\n");
  reject(prefix + "0 0 1 trivial\n");
  reject(prefix + "0 0 1 trivial\nroot 0\nroot 0\n");
  {
    // Map row bits 0,1,2 to premise bits 2,0,1, flip premise bits
    // 0 and 1, and complement the cared output.
    const std::string source = prefix + "3 8 15 small 1\n";
    require(check(source + "3 84 85 npn 0 2 0 1 3 1\nroot 1\n") == 1,
            "NPN must transfer the exact partial specification");
    reject(source + "3 84 85 npn 0 2 0 0 3 1\nroot 1\n");
    reject(source + "3 84 85 npn 0 2 0 1 0 1\nroot 1\n");
    reject(source + "3 84 85 npn 0 2 0 1 3 0\nroot 1\n");
    reject(source + "3 84 87 npn 0 2 0 1 3 1\nroot 1\n");

    Bytes parity4(16), full_care(16, 1);
    for (unsigned row = 0; row < parity4.size(); ++row)
      parity4[row] = (row ^ (row >> 1) ^ (row >> 2) ^ (row >> 3)) & 1;
    const auto generated = generate(4, parity4, full_care);
    require(generated.find(" npn ") != std::string::npos,
            "the producer must reuse an equivalent cofactor proof");
    const auto target = synsat::pack_math_target(4, parity4, full_care);
    require(check(generated, &target) == 8, "NPN reuse must preserve the parity4 bound");
  }

  for (int row = 0; row < 8; ++row) {
    care[row] = 1;
    truth[row] = (0x96 >> row) & 1;  // parity3
  }
  synsat::AigOptions options;
  options.cube_workers = 0;
  options.produce_proof = true;
  options.math_certificate = generate(3, truth, care);
  require(check(options.math_certificate) == 6, "expected exact certified bound 6 for parity3");
  {
    namespace fs = std::filesystem;
    const auto stamp = std::chrono::steady_clock::now().time_since_epoch().count();
    const auto directory = fs::current_path() / ("math-test-" + std::to_string(stamp));
    const auto created = synsat::get_math_certificate(directory, 3, truth, care);
    struct Cleanup {
      const fs::path& file;
      const fs::path& directory;
      ~Cleanup() {
        std::error_code ignored;
        fs::remove(file, ignored);
        fs::remove(directory, ignored);
      }
    } cleanup{created.path, directory};
    require(!created.reused && created.lower == 6, "database must publish a checked proof");
    const auto loaded = synsat::get_math_certificate(directory, 3, truth, care);
    require(loaded.reused && loaded.text == created.text, "database must reuse a checked proof");
    {
      std::ofstream wrong_root(created.path);
      wrong_root << prefix << "3 105 255 small 6\nroot 0\n";
    }
    const auto repaired = synsat::get_math_certificate(directory, 3, truth, care);
    require(!repaired.reused && repaired.text == created.text,
            "database must reconstruct a proof with a mismatched target");
    require(std::distance(fs::directory_iterator(directory), fs::directory_iterator{}) == 1,
            "database should leave only the published proof");
  }
  const synsat::MathTarget wrong{3, 0x69, 0xff};
  reject(options.math_certificate, &wrong);

  const auto math_only = synsat::minimum_aig(3, truth, care, 0, 5, options);
  require(math_only.status == synsat::AigStatus::Unsat && math_only.budgets.empty(),
          "the mathematical certificate should cover the entire requested range");
  options.constructive = true;
  const auto exact_only = synsat::minimum_aig(
      3, truth, care, 0, 6, options, [&](const synsat::AigBudgetResult& budget, double) {
        require(budget.budget == 6 && budget.method != "sat" && budget.stats.decisions == 0,
                "the exact floor and constructive witness should avoid every SAT call");
      });
  require(exact_only.status == synsat::AigStatus::Sat && exact_only.steps == 6,
          "certified enumeration and construction should meet at six gates for parity3");

  // A weaker certificate remains composable with a SAT refutation.
  options.constructive = false;
  options.math_certificate = std::string(header) + "3 150 255 small 5\nroot 0\n";
  int refutations = 0;
  const auto mixed = synsat::minimum_aig(
      3, truth, care, 0, 6, options, [&](const synsat::AigBudgetResult& budget, double) {
        require(budget.budget >= 5, "SAT was called below the certified floor");
        if (budget.status != synsat::AigStatus::Unsat) return;
        const auto proof = synsat::check_drup(budget.cnf, budget.drup);
        require(budget.budget == 5 && proof.ok && proof.refuted, "missing checked DRUP for budget 5");
        ++refutations;
      });
  require(mixed.status == synsat::AigStatus::Sat && mixed.steps == 6 && refutations == 1,
          "math plus DRUP should establish the parity3 minimum");

  options.math_certificate.clear();
  const auto no_certificate = synsat::minimum_aig(3, truth, care, 0, 2, options);
  require(no_certificate.budgets.size() == 2 && no_certificate.budgets.front().budget == 1,
          "proof search without a mathematical certificate must preserve individual budgets");
}

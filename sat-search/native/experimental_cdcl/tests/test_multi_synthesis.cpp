#include "multi_synthesis.hpp"

#include <iostream>
#include <set>
#include <stdexcept>

using namespace synsat;

void require(bool condition, const char* message) {
  if (!condition) throw std::runtime_error(message);
}

// Enumerate attainable sets of actual two-input truth tables, independently
// of the SAT variables, selectors, constructor and witness simulation.
void compare_exhaustive(MultiBasis basis) {
  constexpr int limit = 3;
  const bool counted = basis == MultiBasis::CountedNot;
  const auto pair = [=](int truth) { return counted ? 1 << truth : (1 << truth) | (1 << (15 ^ truth)); };
  std::vector<MultiTarget> specs;
  std::vector<int> matches;
  for (unsigned care = 0; care < 16; ++care) {
    for (unsigned truth = 0; truth < 16; ++truth) {
      if (truth & ~care) continue;
      specs.push_back({truth, care});
      int mask = 0;
      for (unsigned table = 0; table < 16; ++table)
        if (((truth ^ table) & care) == 0) mask |= 1 << table;
      matches.push_back(mask);
    }
  }
  std::vector<std::vector<int>> minima(specs.size(), std::vector<int>(specs.size(), limit + 1));
  std::set<int> states{pair(0) | (1 << 15) | pair(10) | pair(12)};
  for (int level = 0; level <= limit; ++level) {
    std::set<int> next;
    for (int state : states) {
      for (std::size_t a = 0; a < matches.size(); ++a) {
        if (!(state & matches[a])) continue;
        for (std::size_t b = a; b < matches.size(); ++b)
          if ((state & matches[b]) && minima[a][b] > level) minima[a][b] = level;
      }
      for (int a = 0; a < 16; ++a) {
        if (!(state & (1 << a))) continue;
        for (int b = a; b < 16; ++b) {
          if (!(state & (1 << b))) continue;
          next.insert(state | pair(a & b));
        }
        if (counted) next.insert(state | (1 << (15 ^ a)));
      }
    }
    states.swap(next);
  }
  for (std::size_t a = 0; a < specs.size(); ++a) {
    for (std::size_t b = a; b < specs.size(); ++b) {
      const std::vector<MultiTarget> targets{specs[a], specs[b]};
      const int expected = minima[a][b];
      const auto result = synthesize_multi(2, targets, basis, limit);
      if (expected > limit) {
        require(result.status == Result::Unsat, "decision differs from enumeration");
      } else {
        require(result.status == Result::Sat && int(result.witness.gates.size()) == expected,
                "minimum differs from enumeration");
        require(verify_multi(2, targets, basis, result.witness), "minimum witness fails simulation");
      }
    }
  }
}

int main() try {
  compare_exhaustive(MultiBasis::FreeComplement);
  compare_exhaustive(MultiBasis::CountedNot);
  const std::vector<MultiTarget> sharing{{0x88, 0xff}, {0x80, 0xff}, {0xaa, 0xff},
                                        {0x08, 0x0f}, {0, 0}};
  const auto result = synthesize_multi(3, sharing, MultiBasis::FreeComplement, 2);
  require(result.status == Result::Sat && result.witness.gates.size() == 2,
          "shared gate, internal output, primary output or partial care was lost");
  auto wrong = result.witness;
  wrong.outputs[0] = 1;
  require(!verify_multi(3, sharing, MultiBasis::FreeComplement, wrong),
          "verifier accepted the wrong output");
  require(!verify_multi(1, {{1, 3}}, MultiBasis::CountedNot, {{}, {-2}}),
          "counted-NOT verifier accepted a complemented input");
  const auto constants = synthesize_multi(0, {{0, 1}, {1, 1}}, MultiBasis::CountedNot, 0);
  require(constants.status == Result::Sat && constants.witness.gates.empty(),
          "zero-input constant outputs need no gates");
  const auto essential = synthesize_multi(3, {{0x80, 0xe8}}, MultiBasis::FreeComplement, 1);
  require(essential.status == Result::Unsat && essential.sat_calls == 0 &&
          essential.lower_bound == 2, "partial target requires all three inputs");
  return 0;
} catch (const std::exception& error) {
  std::cerr << error.what() << '\n';
  return 1;
}

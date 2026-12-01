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
      const auto component = synthesize_multi(2, targets, basis, limit, 0, true);
      if (expected > limit) {
        require(result.status == Result::Unsat, "decision differs from enumeration");
        require(component.status == Result::Unsat, "component bound changed exhaustive UNSAT result");
      } else {
        require(result.status == Result::Sat && int(result.witness.gates.size()) == expected,
                "minimum differs from enumeration");
        require(verify_multi(2, targets, basis, result.witness), "minimum witness fails simulation");
        require(component.status == Result::Sat && int(component.witness.gates.size()) == expected,
                "component bound changed exhaustive minimum");
      }
    }
  }
}

int main() try {
  compare_exhaustive(MultiBasis::FreeComplement);
  compare_exhaustive(MultiBasis::CountedNot);
  const auto conjunction = [](int inputs, unsigned variables) {
    const int rows = 1 << inputs;
    std::uint64_t truth = 0;
    for (int row = 0; row < rows; ++row)
      if ((static_cast<unsigned>(row) & variables) == variables) truth |= std::uint64_t(1) << row;
    const std::uint64_t care = inputs == 6 ? ~std::uint64_t(0) :
        (std::uint64_t(1) << rows) - 1;
    return MultiTarget{truth, care};
  };
  for (MultiBasis basis : {MultiBasis::FreeComplement, MultiBasis::CountedNot}) {
    const std::vector<MultiTarget> disjoint{conjunction(6, 0b000111), conjunction(6, 0b111000)};
    const auto baseline = synthesize_multi(6, disjoint, basis, 4);
    const auto component = synthesize_multi(6, disjoint, basis, 4, 0, true);
    require(baseline.status == Result::Sat && baseline.initial_lower_bound == 2 &&
            baseline.lower_bound == 4 &&
            baseline.sat_calls == 2 && baseline.conflicts > 0 && baseline.witness.gates.size() == 4,
            "baseline disjoint-support construction changed");
    require(component.status == Result::Sat && component.initial_lower_bound == 4 &&
            component.lower_bound == 4 &&
            component.sat_calls == 0 && component.witness.gates.size() == 4,
            "component bound did not exclude the two smaller budgets");
  }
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

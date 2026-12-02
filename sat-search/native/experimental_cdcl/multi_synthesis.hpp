#pragma once

#include "synsat.hpp"

#include <cstdint>
#include <vector>

namespace synsat {

enum class MultiBasis { FreeComplement, CountedNot };

struct MultiTarget {
  std::uint64_t truth;
  std::uint64_t care;
};

// Wire 1 is false, wires 2 through n+1 are the inputs, and later wires
// are gates in order. Negative wires are complemented. -1 is always true.
// A zero right fanin denotes a unary NOT, available only in CountedNot.
struct MultiGate {
  int left;
  int right;
};

struct MultiWitness {
  std::vector<MultiGate> gates;
  std::vector<int> outputs;
};

struct MultiSynthesisResult {
  Result status = Result::Unknown;
  MultiWitness witness;
  int lower_bound = 0;
  int initial_lower_bound = 0;
  int sat_calls = 0;
  std::uint64_t conflicts = 0;
};

bool verify_multi(int inputs, const std::vector<MultiTarget>& targets,
                  MultiBasis basis, const MultiWitness& witness);

MultiSynthesisResult synthesize_multi(int inputs, const std::vector<MultiTarget>& targets,
                                     MultiBasis basis, int max_gates,
                                     std::uint64_t conflict_limit = 0,
                                     bool component_support_bound = false);

}  // namespace synsat

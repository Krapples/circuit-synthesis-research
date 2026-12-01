#pragma once

#include <cstddef>
#include <cstdint>
#include <iosfwd>
#include <vector>

namespace synsat {

// Positive references are one-based input clause ordinals. Negative
// references are minus the one-based ordinal of a proof addition.
using LrupReference = std::int64_t;

struct LrupStep {
  std::vector<int> literals;
  std::vector<LrupReference> hints;
  LrupReference deletion = 0;
};

void write_lrup_steps(std::ostream& output, std::size_t input_clauses,
                      const std::vector<LrupStep>& steps);

}  // namespace synsat

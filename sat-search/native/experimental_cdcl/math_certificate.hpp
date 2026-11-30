#pragma once

#include <array>
#include <cstdint>
#include <iosfwd>
#include <vector>

namespace synsat {

// Row r sets input i to bit i of r. Truth is masked by care.
struct MathTarget {
  int inputs;
  std::uint64_t truth;
  std::uint64_t care;
};

struct MathBound {
  MathTarget target;
  int lower;
};

// Four-input enumeration visits every circuit through four gates. An
// unreachable completion contributes the lower bound five.
inline constexpr int certified_four_input_cap = 5;
int independent_four_input_lower_bound(MathTarget target);

// Conditional floor for a live first gate. Each pair lists the already
// checked zero/one restrictions for that pin of the specified gate.
int checked_first_gate_floor(MathTarget target, int first, int second, int operation,
    const std::array<MathBound, 2>& first_restrictions,
    const std::array<MathBound, 2>& second_restrictions);

MathTarget pack_math_target(int n, const std::vector<std::uint8_t>& truth,
                            const std::vector<std::uint8_t>& care);

// Free-NOT, two-input AND-type gate model. The text format is:
//   SYNSAT-AIG-BOUND-1
//   n truth care rule [operands]     (one node per line; unsigned decimal)
//   root node-id                    (IDs are zero-based line ordinals)
// Rules: trivial (0), nonliteral (1), read k (k-1), small k (k),
// eliminate a b ids..., fanout a b ids..., max id id. Elimination rules list
// the zero/one cofactor IDs for each bit of a XOR b in increasing input order.
// The small rule exhausts AIGs through k-1 gates for at most three inputs
// and accepts claims up to six gates.
// The small4 rule is for four inputs and accepts claims up to five gates.
// The npn rule takes a premise ID, n axes, an input phase mask and an output
// phase bit. Map target row r to the premise by permuting its bits and XORing
// the mask. The output phase applies to the cared truth bits only.
// Throws on invalid inferences, malformed data, or a wrong target.
MathBound check_math_certificate(std::istream& input, const MathTarget* expected = nullptr);

}  // namespace synsat

#pragma once
#include "synthesis.hpp"
#include <cstdint>
#include <string>
#include <vector>
namespace synsat {
struct ConstructiveResult {
  bool found = false;
  int output_node = -1;
  bool output_inverted = false;
  bool output_is_constant = false;
  int constant_value = 0;
  std::vector<AigGate> gates;
  std::uint64_t attempts = 0;
  std::string method;
};
// A bounded, witness-only search. Failure has no lower-bound implications.
ConstructiveResult construct_aig(int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, int max_gates, int stop_at,
    const AigOptions& options);
// Stores complete-function witnesses only; validates on both insertion and load.
void append_witness_cache(const std::string& path,int n,
    const std::vector<std::uint8_t>& truth,const std::vector<std::uint8_t>& care,
    const AigMinimumResult& result);
}

#pragma once
#include <cstdint>
#include <vector>
namespace synsat {
bool proof_checked_bounds_enabled();
// Sound structural bounds and an exhaustive <=3-input table. The optional
// historical table is conditional on archived solver verdicts, not certificates.
// The optional partial-care fanout recurrence applies through six remaining inputs.
int circuit_lower_bound(int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, bool trust_archived = false,
    bool fanout = false);
// Gates >= (minimum number of inputs whose values separate every cared 0-row
// from every cared 1-row) - 1. Cheap; valid for partial specifications.
int read_set_lower_bound(int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care);
int restricted_circuit_lower_bound(int n, const std::vector<std::uint8_t>& truth,
    const std::vector<std::uint8_t>& care, const std::vector<int>& inputs,
    int assignment, bool trust_archived = false, bool fanout = false);
}

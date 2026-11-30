#pragma once

#include <cstddef>
#include <iosfwd>
#include <string>
#include <vector>

namespace synsat {

struct LrupCheckResult {
  bool ok = false;
  bool refuted = false;
  std::size_t lemmas = 0;
  std::size_t deletions = 0;
  std::size_t failed_line = 0;
  std::string message;
};

// Checks the ordered positive-hint subset of ASCII LRAT.
LrupCheckResult check_lrup(const std::vector<std::vector<int>>& cnf, std::istream& proof);

}  // namespace synsat

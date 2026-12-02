#pragma once

#include "lrup_proof.hpp"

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

// Checks the ordered positive-hint subset of ASCII LRAT. A checked empty
// clause covers all requirements. Otherwise each required clause must occur
// among the checked additions, up to literal order and duplicates.
LrupCheckResult check_lrup(const std::vector<std::vector<int>>& cnf, std::istream& proof,
                          const std::vector<std::vector<int>>& required = {});
LrupCheckResult check_lrup_steps(const std::vector<std::vector<int>>& cnf,
                                const std::vector<LrupStep>& proof,
                                const std::vector<std::vector<int>>& required);

}  // namespace synsat

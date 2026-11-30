#pragma once

#include <cstdint>
#include <filesystem>
#include <string>
#include <vector>

namespace synsat {

struct StoredMathCertificate {
  std::filesystem::path path;
  std::string text;
  int lower;
  bool reused;
};

// Keys include the exact cared specification and proof format. Every hit is
// checked against the requested target before it can supply a bound.
StoredMathCertificate get_math_certificate(const std::filesystem::path& directory, int n,
                                            const std::vector<std::uint8_t>& truth,
                                            const std::vector<std::uint8_t>& care,
                                            bool enumerate_four = false);

}  // namespace synsat

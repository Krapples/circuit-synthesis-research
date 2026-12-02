#pragma once

#include "lrup_proof.hpp"

#include <cstddef>
#include <iosfwd>
#include <vector>

namespace synsat {

constexpr std::size_t kMaxCertificateCubes = 4096;

struct CubeLrupPart {
  std::vector<std::vector<int>> cnf;
  std::vector<LrupStep> proof;
  std::vector<std::size_t> cubes;
};

struct CubeLrupCertificate {
  std::size_t base_clauses = 0;
  int base_variables = 0;
  std::vector<std::vector<int>> selectors;
  std::vector<CubeLrupPart> parts;
};

std::vector<std::vector<int>> cube_exclusions(const std::vector<std::vector<int>>& selectors,
                                              const std::vector<std::size_t>& cubes);

// The caller must have checked each part's LRUP log against its CNF and
// cube_exclusions. This checks the common base and exhaustive coverage.
std::size_t check_cube_coverage(const CubeLrupCertificate& certificate);

void write_cube_lrup(std::ostream& output, const CubeLrupCertificate& certificate);

// Verifies the complete portable package, including each worker's LRUP log.
// The represented CNF is the common base and all extensions, with variables
// above base_variables renamed into disjoint ranges for the different parts.
std::size_t check_cube_lrup(std::istream& input);

}  // namespace synsat

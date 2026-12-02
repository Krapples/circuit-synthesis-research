#include "cube_certificate.hpp"

#include "lrup_check.hpp"

#include <algorithm>
#include <istream>
#include <limits>
#include <ostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>

namespace synsat {
namespace {

constexpr char kHeader[] = "SYNSAT-CUBE-LRUP-1";

void require(bool condition, const char* message) {
  if (!condition) throw std::invalid_argument(message);
}

std::size_t product(const std::vector<std::vector<int>>& selectors) {
  require(!selectors.empty(), "cube certificate has no selector groups");
  std::size_t count = 1;
  for (const auto& group : selectors) {
    require(!group.empty() && group.size() <= kMaxCertificateCubes / count,
            "invalid cube product");
    count *= group.size();
  }
  return count;
}

void write_clause(std::ostream& output, const std::vector<int>& clause) {
  for (int literal : clause) output << literal << ' ';
  output << "0\n";
}

std::vector<int> read_clause(std::istream& input) {
  std::vector<int> clause;
  int literal = 0;
  while (input >> literal) {
    if (literal == 0) return clause;
    require(literal != std::numeric_limits<int>::min(), "invalid cube certificate literal");
    clause.push_back(literal);
  }
  throw std::invalid_argument("truncated cube certificate clause");
}

}  // namespace

std::vector<std::vector<int>> cube_exclusions(const std::vector<std::vector<int>>& selectors,
                                              const std::vector<std::size_t>& cubes) {
  const std::size_t count = product(selectors);
  std::vector<std::vector<int>> exclusions;
  exclusions.reserve(cubes.size());
  for (std::size_t cube : cubes) {
    require(cube < count, "cube index out of range");
    auto& clause = exclusions.emplace_back();
    for (const auto& group : selectors) {
      const int selector = group[cube % group.size()];
      require(selector > 0, "invalid cube selector");
      clause.push_back(-selector);
      cube /= group.size();
    }
  }
  return exclusions;
}

std::size_t check_cube_coverage(const CubeLrupCertificate& certificate) {
  const std::size_t count = product(certificate.selectors);
  require(!certificate.parts.empty() && certificate.base_variables > 0,
          "cube certificate has no common base");
  const auto base_size = certificate.base_clauses;
  const auto& base = certificate.parts.front().cnf;
  require(base.size() >= base_size, "truncated common cube base");
  const auto base_end = base.begin() + static_cast<std::ptrdiff_t>(base_size);
  for (auto at = base.begin(); at != base_end; ++at)
    for (const auto literal : *at)
      require(literal != 0 && literal <= certificate.base_variables &&
                  literal >= -certificate.base_variables,
              "base clause uses a variable outside the shared range");
  std::unordered_set<int> selectors_seen;
  for (auto group : certificate.selectors) {
    for (int selector : group)
      require(selector > 0 && selector <= certificate.base_variables &&
                  selectors_seen.insert(selector).second,
              "selector groups must use distinct positive shared variables");
    std::sort(group.begin(), group.end());
    const auto same_group = [&](const std::vector<int>& clause) {
      return clause.size() == group.size() &&
             std::is_permutation(clause.begin(), clause.end(), group.begin());
    };
    require(std::any_of(base.begin(), base_end, same_group),
            "the common CNF does not require a selector from a group");
  }
  std::vector<bool> covered(count);
  std::size_t verified = 0;
  for (const auto& part : certificate.parts) {
    require(part.cnf.size() >= base_size && std::equal(base.begin(), base_end, part.cnf.begin()),
            "worker CNF has a different common base");
    require(!part.cubes.empty(), "worker supplies no cube exclusions");
    for (const auto cube : part.cubes) {
      require(cube < count && !covered[cube], "duplicate or invalid cube in certificate");
      covered[cube] = true;
      ++verified;
    }
  }
  require(verified == count, "cube certificate does not cover the selector product");
  return verified;
}

void write_cube_lrup(std::ostream& output, const CubeLrupCertificate& certificate) {
  output << kHeader << '\n' << certificate.base_variables << ' ' << certificate.base_clauses
         << ' ' << certificate.selectors.size() << ' ' << certificate.parts.size() << '\n';
  for (const auto& group : certificate.selectors) write_clause(output, group);
  const auto& base = certificate.parts.front().cnf;
  for (std::size_t i = 0; i < certificate.base_clauses; ++i) write_clause(output, base[i]);
  for (const auto& part : certificate.parts) {
    output << part.cubes.size() << ' ' << part.cnf.size() - certificate.base_clauses
           << ' ' << part.proof.size() << '\n';
    for (auto cube : part.cubes) output << cube << ' ';
    output << '\n';
    for (std::size_t i = certificate.base_clauses; i < part.cnf.size(); ++i)
      write_clause(output, part.cnf[i]);
    write_lrup_steps(output, part.cnf.size(), part.proof);
  }
}

std::size_t check_cube_lrup(std::istream& input) {
  CubeLrupCertificate certificate;
  std::string magic;
  std::size_t groups = 0, parts = 0;
  require(static_cast<bool>(input >> magic >> certificate.base_variables >>
                           certificate.base_clauses >> groups >> parts) &&
              magic == kHeader && groups > 0 && groups <= kMaxCertificateCubes &&
              parts > 0 && parts <= kMaxCertificateCubes,
          "invalid cube LRUP header");
  for (std::size_t i = 0; i < groups; ++i) certificate.selectors.push_back(read_clause(input));
  const auto count = product(certificate.selectors);
  std::vector<std::vector<int>> base;
  for (std::size_t i = 0; i < certificate.base_clauses; ++i) base.push_back(read_clause(input));
  for (std::size_t i = 0; i < parts; ++i) {
    auto& part = certificate.parts.emplace_back();
    std::size_t cubes = 0, extension = 0, lines = 0;
    require(static_cast<bool>(input >> cubes >> extension >> lines) && cubes > 0 && cubes <= count,
            "invalid cube LRUP worker header");
    for (std::size_t j = 0; j < cubes; ++j) {
      std::size_t cube = 0;
      require(static_cast<bool>(input >> cube), "truncated cube index list");
      part.cubes.push_back(cube);
    }
    part.cnf = base;
    for (std::size_t j = 0; j < extension; ++j) part.cnf.push_back(read_clause(input));
    std::string line;
    require(static_cast<bool>(std::getline(input, line)) &&
                line.find_first_not_of(" \t\r") == std::string::npos,
            "unexpected text before worker LRUP log");
    std::ostringstream proof;
    for (std::size_t j = 0; j < lines; ++j) {
      require(static_cast<bool>(std::getline(input, line)), "truncated worker LRUP log");
      proof << line << '\n';
    }
    std::istringstream trace(proof.str());
    const auto check = check_lrup(part.cnf, trace, cube_exclusions(certificate.selectors, part.cubes));
    if (!check.ok) throw std::invalid_argument("worker LRUP check failed: " + check.message);
  }
  input >> std::ws;
  require(input.eof() && !input.bad(), "unexpected data after cube LRUP certificate");
  return check_cube_coverage(certificate);
}

}  // namespace synsat

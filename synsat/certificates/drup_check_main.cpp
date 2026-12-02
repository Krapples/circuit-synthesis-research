// synsat_drup_check CNF DRUP: checks that DRUP refutes CNF (forward RUP check).
// Prints one JSON line; exit status 0 only for a checked refutation.
#include "drup_check.hpp"

#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>

namespace {
std::string read_file(const char* path) {
  std::ifstream input(path, std::ios::binary);
  if (!input) throw std::runtime_error(std::string("cannot open ") + path);
  std::ostringstream buffer;
  buffer << input.rdbuf();
  return buffer.str();
}
}  // namespace

int main(int argc, char** argv) {
  if (argc != 3) {
    std::cerr << "usage: synsat_drup_check CNF DRUP\n";
    return 2;
  }
  try {
    const auto begin = std::chrono::steady_clock::now();
    const auto cnf = synsat::read_dimacs(read_file(argv[1]));
    const auto result = synsat::check_drup(cnf, read_file(argv[2]));
    const double seconds =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
    std::cout << "{\"ok\":" << (result.ok ? "true" : "false")
              << ",\"refuted\":" << (result.refuted ? "true" : "false")
              << ",\"clauses\":" << cnf.size() << ",\"lemmas\":" << result.lemmas
              << ",\"deletions\":" << result.deletions
              << ",\"failed_lemma\":" << result.failed_lemma << ",\"seconds\":" << seconds
              << ",\"message\":\"" << result.message << "\"}\n";
    return result.ok && result.refuted ? 0 : 1;
  } catch (const std::exception& error) {
    std::cerr << "error: " << error.what() << '\n';
    return 2;
  }
}

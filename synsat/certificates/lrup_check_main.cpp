#include "drup_check.hpp"
#include "lrup_check.hpp"

#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>

int main(int argc, char** argv) {
  if (argc != 3) {
    std::cerr << "usage: synsat_lrup_check CNF LRAT\n";
    return 2;
  }
  try {
    std::ifstream cnf_input(argv[1], std::ios::binary);
    std::ifstream proof_input(argv[2], std::ios::binary);
    if (!cnf_input || !proof_input) throw std::runtime_error("cannot open CNF or proof");
    std::ostringstream cnf_text;
    cnf_text << cnf_input.rdbuf();
    if (cnf_input.bad()) throw std::runtime_error("cannot read CNF");
    const auto cnf = synsat::read_dimacs(cnf_text.str());
    const auto check = synsat::check_lrup(cnf, proof_input);
    std::cout << "{\"ok\":" << (check.ok ? "true" : "false")
              << ",\"refuted\":" << (check.refuted ? "true" : "false")
              << ",\"clauses\":" << cnf.size()
              << ",\"lemmas\":" << check.lemmas << ",\"deletions\":" << check.deletions
              << ",\"failed_line\":" << check.failed_line
              << ",\"message\":\"" << check.message << "\"}\n";
    return check.ok && check.refuted ? 0 : 1;
  } catch (const std::exception& error) {
    std::cerr << "error: " << error.what() << '\n';
    return 2;
  }
}

#include "synsat.hpp"

#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace {
bool read_dimacs(std::istream& input, synsat::Solver& solver, int& declared_variables) {
  std::string token;
  int declared_clauses = -1;
  int actual_clauses = 0;
  std::vector<int> clause;
  bool have_header = false;

  while (input >> token) {
    if (token == "c") {
      std::string remainder;
      std::getline(input, remainder);
      continue;
    }
    if (token == "p") {
      if (have_header) return false;
      std::string format;
      if (!(input >> format >> declared_variables >> declared_clauses) || format != "cnf" ||
          declared_variables < 0 || declared_clauses < 0) return false;
      have_header = true;
      continue;
    }
    if (!have_header) return false;
    std::istringstream number(token);
    int literal = 0;
    char extra = 0;
    if (!(number >> literal) || (number >> extra)) return false;
    if (literal == 0) {
      solver.add_clause(clause); // An inconsistent formula is valid DIMACS and solves as UNSAT.
      clause.clear();
      ++actual_clauses;
    } else {
      const long long variable = literal < 0 ? -static_cast<long long>(literal) : literal;
      if (variable > declared_variables) return false;
      clause.push_back(literal);
    }
  }
  if (!clause.empty() || actual_clauses != declared_clauses) return false;
  for (int variable = 1; variable <= declared_variables; ++variable)
    solver.set_variable_scope(variable, {});
  return have_header;
}
}

int main(int argc, char** argv) {
  synsat::ReducePolicy policy = synsat::ReducePolicy::Lbd;
  std::string input_path;
  std::string proof_path;
  bool print_stats = false;
  for (int i = 1; i < argc; ++i) {
    const std::string arg = argv[i];
    if (arg == "--reduce" && i + 1 < argc) {
      const std::string value = argv[++i];
      if (value == "lbd") policy = synsat::ReducePolicy::Lbd;
      else if (value == "size") policy = synsat::ReducePolicy::Size;
      else if (value == "scope") policy = synsat::ReducePolicy::Scope;
      else { std::cerr << "unknown reduction policy: " << value << '\n'; return 2; }
    } else if (arg == "--proof" && i + 1 < argc) {
      proof_path = argv[++i];
    } else if (arg == "--stats") {
      print_stats = true;
    } else if (arg == "--help") {
      std::cout << "usage: synsat_cli [--reduce lbd|size|scope] [--proof FILE] [--stats] [DIMACS.cnf]\n";
      return 0;
    } else if (!arg.empty() && arg[0] == '-') {
      std::cerr << "unknown option: " << arg << '\n'; return 2;
    } else if (input_path.empty()) {
      input_path = arg;
    } else {
      std::cerr << "only one input file is supported\n"; return 2;
    }
  }

  std::ifstream file;
  std::istream* input = &std::cin;
  if (!input_path.empty()) {
    file.open(input_path);
    if (!file) { std::cerr << "cannot open input: " << input_path << '\n'; return 2; }
    input = &file;
  }

  synsat::Solver solver;
  solver.set_reduce_policy(policy);
  solver.set_proof_enabled(!proof_path.empty());
  int variables = 0;
  if (!read_dimacs(*input, solver, variables)) {
    std::cerr << "invalid or incomplete DIMACS CNF input\n";
    return 2;
  }

  const synsat::Result result = solver.solve();
  if (result == synsat::Result::Sat) {
    std::cout << "s SATISFIABLE\nv";
    int column = 0;
    for (int literal : solver.model()) {
      std::cout << ' ' << literal;
      if (++column == 20) { std::cout << "\nv"; column = 0; }
    }
    std::cout << " 0\n";
  } else if (result == synsat::Result::Unsat) {
    std::cout << "s UNSATISFIABLE\n";
    if (!proof_path.empty()) {
      std::ofstream proof(proof_path, std::ios::binary);
      if (!proof) { std::cerr << "cannot open proof output: " << proof_path << '\n'; return 2; }
      proof << solver.drup_proof();
    }
  } else {
    std::cout << "s UNKNOWN\n";
  }

  if (print_stats) {
    const synsat::Stats s = solver.stats();
    std::cerr << "c conflicts " << s.conflicts << " decisions " << s.decisions
              << " propagations " << s.propagations << " restarts " << s.restarts
              << " learned " << s.learned << " deleted " << s.deleted
              << " reason_uses " << s.reason_uses << '\n';
  }
  return result == synsat::Result::Sat ? 10 : result == synsat::Result::Unsat ? 20 : 0;
}

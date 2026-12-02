#include "synsat.hpp"

#include <charconv>
#include <fstream>
#include <iostream>
#include <stdexcept>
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
    if (token[0] == 'c') { // "c", and also comments written without a space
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
    // from_chars: no stream construction per literal (the old istringstream
    // dominated parse time on large CNFs); still rejects trailing garbage.
    // It does not accept a leading '+', which the old parser did.
    int literal = 0;
    const char* first = token.data();
    const char* last = first + token.size();
    if (*first == '+') ++first;
    const auto parsed = std::from_chars(first, last, literal);
    if (parsed.ec != std::errc() || parsed.ptr != last) return false;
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

int main(int argc, char** argv) try {
  synsat::ReducePolicy policy = synsat::ReducePolicy::Lbd;
  synsat::RestartPolicy restart = synsat::RestartPolicy::Geometric;
  std::string input_path;
  std::string proof_path;
  std::string lrup_path;
  bool print_stats = false;
  bool blocking_literals = false;
  bool synthesis_branching = false;
  bool clause_subsumption = false;
  bool binary_implication_simplification = false;
  for (int i = 1; i < argc; ++i) {
    const std::string arg = argv[i];
    if (arg == "--reduce" && i + 1 < argc) {
      const std::string value = argv[++i];
      if (value == "lbd") policy = synsat::ReducePolicy::Lbd;
      else if (value == "size") policy = synsat::ReducePolicy::Size;
      else if (value == "scope") policy = synsat::ReducePolicy::Scope;
      else if (value == "tiered-lbd") policy = synsat::ReducePolicy::TieredLbd;
      else { std::cerr << "unknown reduction policy: " << value << '\n'; return 2; }
    } else if (arg == "--proof" && i + 1 < argc) {
      proof_path = argv[++i];
    } else if (arg == "--lrup" && i + 1 < argc) {
      lrup_path = argv[++i];
      if (lrup_path.empty()) throw std::invalid_argument("--lrup needs an output path");
    } else if (arg == "--restart" && i + 1 < argc) {
      const std::string value = argv[++i];
      if (value == "geometric") restart = synsat::RestartPolicy::Geometric;
      else if (value == "luby") restart = synsat::RestartPolicy::Luby;
      else if (value == "dynamic-lbd") restart = synsat::RestartPolicy::DynamicLbd;
      else { std::cerr << "unknown restart policy: " << value << '\n'; return 2; }
    } else if (arg == "--stats") {
      print_stats = true;
    } else if (arg == "--blocking-literals") {
      blocking_literals = true;
    } else if (arg == "--synthesis-branching") {
      synthesis_branching = true;
    } else if (arg == "--clause-subsumption") {
      clause_subsumption = true;
    } else if (arg == "--binary-implication-simplification") {
      binary_implication_simplification = true;
    } else if (arg == "--help") {
      std::cout << "usage: synsat_cli [--reduce lbd|size|scope|tiered-lbd] [--restart geometric|luby|dynamic-lbd] [--blocking-literals] [--synthesis-branching] [--clause-subsumption] [--binary-implication-simplification] [--proof FILE | --lrup FILE] [--stats] [DIMACS.cnf]\n";
      return 0;
    } else if (!arg.empty() && arg[0] == '-') {
      std::cerr << "unknown option: " << arg << '\n'; return 2;
    } else if (input_path.empty()) {
      input_path = arg;
    } else {
      std::cerr << "only one input file is supported\n"; return 2;
    }
  }

  if (!proof_path.empty() && !lrup_path.empty()) {
    std::cerr << "choose either --proof or --lrup\n";
    return 2;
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
  solver.set_restart_policy(restart);
  solver.set_synthesis_branching(synthesis_branching);
  solver.set_clause_subsumption(clause_subsumption);
  solver.set_binary_implication_simplification(binary_implication_simplification);
  solver.set_blocking_literals(blocking_literals);
  solver.set_proof_enabled(!proof_path.empty());
  if (!lrup_path.empty()) solver.enable_lrup();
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
    const auto& output_path = lrup_path.empty() ? proof_path : lrup_path;
    if (!output_path.empty()) {
      std::ofstream proof(output_path, std::ios::binary);
      if (!proof) { std::cerr << "cannot open proof output: " << output_path << '\n'; return 2; }
      if (lrup_path.empty()) proof << solver.drup_proof();
      else solver.write_lrup(proof);
      proof.close();
      if (!proof) { std::cerr << "cannot finish proof output: " << output_path << '\n'; return 2; }
    }
  } else {
    std::cout << "s UNKNOWN\n";
  }

  if (print_stats) {
    const synsat::Stats s = solver.stats();
    std::cerr << "c conflicts " << s.conflicts << " decisions " << s.decisions
              << " propagations " << s.propagations << " restarts " << s.restarts
              << " learned " << s.learned << " deleted " << s.deleted
              << " reason_uses " << s.reason_uses
              << " blocker_hits " << s.watcher_blocker_hits
              << " watcher_visits " << s.watcher_visits
              << " clause_fetches " << s.watcher_clause_fetches
              << " stale_watchers " << s.watcher_stale_entries
              << " watch_moves " << s.watcher_relocations
              << " binary_visits " << s.binary_visits
              << " binary_propagations " << s.binary_propagations
              << " binary_conflicts " << s.binary_conflicts
              << " minimized_literals " << s.learned_literals_removed
              << " gc_runs " << s.garbage_collections
              << " clauses_relocated " << s.clauses_relocated
              << " watcher_clause_remaps " << s.watcher_clause_remaps
              << " binary_clause_remaps " << s.binary_clause_remaps
              << " long_clause_literal_scans " << s.long_clause_literal_scans
              << " lbd_updates " << s.learned_lbd_updates
              << " subsumed_clauses " << s.subsumed_clauses
              << " binary_clauses_simplified " << s.binary_clauses_simplified << '\n';
  }
  return result == synsat::Result::Sat ? 10 : result == synsat::Result::Unsat ? 20 : 0;
} catch (const std::exception& error) {
  std::cerr << "synsat_cli: " << error.what() << '\n';
  return 2;
}

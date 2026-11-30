#pragma once

#include <cstddef>
#include <string>
#include <vector>

namespace synsat {

// Forward DRUP checker, independent of the solver (it shares no code with
// synsat.cpp). Every lemma must be RUP with respect to the input clauses and
// the lemmas before it: assigning its negation and running unit propagation
// must reach a conflict. Deletion lines ("d ...") are ignored; keeping a clause
// only makes RUP easier, and every kept clause is implied by the input, so the
// check stays sound. A proof refutes the input when it derives the empty
// clause, which is RUP exactly when unit propagation at the root conflicts.
struct DrupCheckResult {
  bool ok = false;            // every lemma checked was RUP
  bool refuted = false;       // the empty clause was derived
  std::size_t lemmas = 0;     // lemmas read
  std::size_t failed_lemma = 0;  // 1-based index of the first non-RUP lemma, 0 if none
  std::string message;
};

DrupCheckResult check_drup(const std::vector<std::vector<int>>& cnf, const std::string& proof);

// Reads a DIMACS CNF ("p cnf" header and "c" comments allowed).
std::vector<std::vector<int>> read_dimacs(const std::string& text);

}  // namespace synsat

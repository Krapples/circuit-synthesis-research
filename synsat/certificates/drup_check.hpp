#pragma once

#include <cstddef>
#include <string>
#include <vector>

namespace synsat {

struct DrupStep;

// Forward DRUP checker, independent of the solver (it shares no code with
// synsat.cpp). Every lemma must be RUP with respect to the input clauses and
// the lemmas before it: assigning its negation and running unit propagation
// must reach a conflict. A deletion line ("d ...") drops the most recent live
// clause with the same literal set (matched by a 64-bit hash of the sorted
// literals; a collision would only drop a different clause, which can make a
// check fail but never pass). Deleting clauses only makes RUP harder, so the
// check stays sound. Root-level units are kept after their clauses are deleted:
// they are implied by the input. Deleting a clause that is not present is
// ignored. A proof refutes the input when it derives the empty clause, which is
// RUP exactly when unit propagation at the root conflicts.
struct DrupCheckResult {
  bool ok = false;            // every lemma checked was RUP
  bool refuted = false;       // the empty clause was derived
  std::size_t lemmas = 0;     // lemmas read
  std::size_t deletions = 0;  // deletion lines that removed a clause
  std::size_t failed_lemma = 0;  // 1-based index of the first non-RUP lemma, 0 if none
  std::string message;
};

DrupCheckResult check_drup(const std::vector<std::vector<int>>& cnf, const std::string& proof);

// Checks a worker's in-memory proof log with duplicate-free additions.
// Unless it refutes the base CNF, every required clause must appear among
// its verified additions.
DrupCheckResult check_drup_steps(const std::vector<std::vector<int>>& cnf,
                                const std::vector<DrupStep>& steps,
                                const std::vector<std::vector<int>>& required_clauses);

// Reads a DIMACS CNF ("p cnf" header and "c" comments allowed).
std::vector<std::vector<int>> read_dimacs(const std::string& text);

}  // namespace synsat

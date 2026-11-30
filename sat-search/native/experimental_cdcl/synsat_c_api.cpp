#include "synsat.hpp"
#include "synsat_c_api.h"

#include <algorithm>
#include <new>
#include <vector>

struct SynsatHandle {
  synsat::Solver solver;
};

namespace {
synsat::Solver* get(SynsatHandle* handle) { return handle ? &handle->solver : nullptr; }
}

extern "C" {
SynsatHandle* synsat_create(int reduce_policy) {
  try {
    auto* handle = new SynsatHandle();
    if (reduce_policy >= 0 && reduce_policy <= 3)
      handle->solver.set_reduce_policy(static_cast<synsat::ReducePolicy>(reduce_policy));
    return handle;
  } catch (...) { return nullptr; }
}

void synsat_destroy(SynsatHandle* handle) { delete handle; }

int synsat_add_clause(SynsatHandle* handle, const int* literals, size_t count) {
  auto* solver = get(handle);
  if (!solver || (count && !literals)) return 0;
  try {
    std::vector<int> input;
    if (count) input.assign(literals, literals + count);
    return solver->add_clause(input) ? 1 : 0;
  }
  catch (...) { return 0; }
}

void synsat_set_variable_scope(SynsatHandle* handle, int variable, int role, int gate, int row) {
  auto* solver = get(handle);
  if (!solver || role < 0 || role > 6) return;
  // set_variable_scope throws for variable <= 0 and may throw bad_alloc; an
  // exception must not cross the extern "C" boundary (MSVC /EHsc assumes it
  // cannot, so it would terminate the host process).
  try {
    solver->set_variable_scope(variable, {static_cast<synsat::VarRole>(role), gate, row});
  } catch (...) {}
}

void synsat_set_reduce_interval(SynsatHandle* handle, uint64_t learned_clause_interval) {
  if (auto* solver = get(handle)) solver->set_reduce_interval(learned_clause_interval);
}

void synsat_set_restart_policy(SynsatHandle* handle, int restart_policy) {
  auto* solver = get(handle);
  if (!solver || restart_policy < 0 || restart_policy > 2) return;
  solver->set_restart_policy(static_cast<synsat::RestartPolicy>(restart_policy));
}

void synsat_set_synthesis_branching(SynsatHandle* handle, int enabled) {
  if (auto* solver = get(handle)) solver->set_synthesis_branching(enabled != 0);
}

void synsat_set_clause_subsumption(SynsatHandle* handle, int enabled) {
  if (auto* solver = get(handle)) solver->set_clause_subsumption(enabled != 0);
}

void synsat_set_binary_implication_simplification(SynsatHandle* handle, int enabled) {
  if (auto* solver = get(handle)) solver->set_binary_implication_simplification(enabled != 0);
}

void synsat_set_blocking_literals(SynsatHandle* handle, int enabled) {
  if (auto* solver = get(handle)) solver->set_blocking_literals(enabled != 0);
}

void synsat_set_clause_minimization(SynsatHandle* handle, int enabled) {
  if (auto* solver = get(handle)) solver->set_clause_minimization(enabled != 0);
}

void synsat_set_proof_enabled(SynsatHandle* handle, int enabled) {
  if (auto* solver = get(handle)) solver->set_proof_enabled(enabled != 0);
}

void synsat_set_limits(SynsatHandle* handle, uint64_t conflict_limit, uint64_t propagation_limit) {
  if (auto* solver = get(handle)) solver->set_limits(conflict_limit, propagation_limit);
}

int synsat_solve(SynsatHandle* handle, const int* assumptions, size_t count) {
  auto* solver = get(handle);
  if (!solver || (count && !assumptions)) return SYNSAT_UNKNOWN;
  try {
    std::vector<int> input;
    if (count) input.assign(assumptions, assumptions + count);
    return static_cast<int>(solver->solve(input));
  } catch (...) { return SYNSAT_UNKNOWN; }
}

size_t synsat_copy_model(SynsatHandle* handle, int* output, size_t capacity) {
  auto* solver = get(handle);
  if (!solver) return 0;
  const auto& model = solver->model();
  if (output) std::copy_n(model.begin(), std::min(capacity, model.size()), output);
  return model.size();
}

size_t synsat_copy_proof(SynsatHandle* handle, char* output, size_t capacity) {
  auto* solver = get(handle);
  if (!solver) return 0;
  std::string proof;
  try { proof = solver->drup_proof(); } catch (...) { return 0; }
  const size_t required = proof.size() + 1;
  if (output && capacity) {
    const size_t copied = std::min(proof.size(), capacity - 1);
    std::copy_n(proof.data(), copied, output);
    output[copied] = '\0';
  }
  return required;
}

int synsat_get_stats(SynsatHandle* handle, SynsatStats* output) {
  auto* solver = get(handle);
  if (!solver || !output) return 0;
  const synsat::Stats stats = solver->stats();
  *output = {stats.conflicts, stats.decisions, stats.propagations, stats.restarts,
             stats.learned, stats.deleted, stats.reason_uses, stats.watcher_blocker_hits,
             stats.watcher_visits, stats.watcher_clause_fetches,
             stats.watcher_stale_entries, stats.watcher_relocations,
             stats.binary_visits, stats.binary_propagations, stats.binary_conflicts,
             stats.learned_literals_before_minimization,
             stats.learned_literals_removed, stats.garbage_collections,
             stats.clauses_relocated, stats.watcher_clause_remaps,
             stats.binary_clause_remaps, stats.long_clause_literal_scans,
             stats.learned_lbd_updates,
             stats.subsumed_clauses, stats.binary_clauses_simplified};
  return 1;
}

int synsat_variable_count(SynsatHandle* handle) {
  auto* solver = get(handle);
  return solver ? solver->variable_count() : 0;
}

int synsat_clause_count(SynsatHandle* handle) {
  auto* solver = get(handle);
  return solver ? solver->clause_count() : 0;
}

void synsat_interrupt(SynsatHandle* handle) {
  if (auto* solver = get(handle)) solver->interrupt();
}

void synsat_clear_interrupt(SynsatHandle* handle) {
  if (auto* solver = get(handle)) solver->clear_interrupt();
}
} // extern "C"

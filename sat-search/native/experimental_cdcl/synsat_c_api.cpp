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
    if (reduce_policy >= 0 && reduce_policy <= 2)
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
  solver->set_variable_scope(variable, {static_cast<synsat::VarRole>(role), gate, row});
}

void synsat_set_reduce_interval(SynsatHandle* handle, uint64_t learned_clause_interval) {
  if (auto* solver = get(handle)) solver->set_reduce_interval(learned_clause_interval);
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
  const std::string proof = solver->drup_proof();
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
             stats.learned, stats.deleted, stats.reason_uses};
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

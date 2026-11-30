#pragma once

#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32)
#  if defined(SYNSAT_BUILD_DLL)
#    define SYNSAT_API __declspec(dllexport)
#  else
#    define SYNSAT_API __declspec(dllimport)
#  endif
#else
#  define SYNSAT_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

typedef struct SynsatHandle SynsatHandle;

typedef struct SynsatStats {
  uint64_t conflicts;
  uint64_t decisions;
  uint64_t propagations;
  uint64_t restarts;
  uint64_t learned;
  uint64_t deleted;
  uint64_t reason_uses;
  uint64_t watcher_blocker_hits;
  uint64_t watcher_visits;
  uint64_t watcher_clause_fetches;
  uint64_t watcher_stale_entries;
  uint64_t watcher_relocations;
  uint64_t binary_visits;
  uint64_t binary_propagations;
  uint64_t binary_conflicts;
  uint64_t learned_literals_before_minimization;
  uint64_t learned_literals_removed;
  uint64_t garbage_collections;
  uint64_t clauses_relocated;
  uint64_t watcher_clause_remaps;
  uint64_t binary_clause_remaps;
  uint64_t long_clause_literal_scans;
  uint64_t learned_lbd_updates;
  uint64_t subsumed_clauses;
  uint64_t binary_clauses_simplified;
} SynsatStats;

enum {
  SYNSAT_UNKNOWN = 0,
  SYNSAT_SAT = 10,
  SYNSAT_UNSAT = 20
};

SYNSAT_API SynsatHandle* synsat_create(int reduce_policy);
SYNSAT_API void synsat_destroy(SynsatHandle* handle);
SYNSAT_API int synsat_add_clause(SynsatHandle* handle, const int* literals, size_t count);
SYNSAT_API void synsat_set_variable_scope(SynsatHandle* handle, int variable, int role, int gate, int row);
SYNSAT_API void synsat_set_reduce_interval(SynsatHandle* handle, uint64_t learned_clause_interval);
SYNSAT_API void synsat_set_restart_policy(SynsatHandle* handle, int restart_policy);
SYNSAT_API void synsat_set_synthesis_branching(SynsatHandle* handle, int enabled);
SYNSAT_API void synsat_set_clause_subsumption(SynsatHandle* handle, int enabled);
SYNSAT_API void synsat_set_binary_implication_simplification(SynsatHandle* handle, int enabled);
SYNSAT_API void synsat_set_blocking_literals(SynsatHandle* handle, int enabled);
SYNSAT_API void synsat_set_clause_minimization(SynsatHandle* handle, int enabled);
SYNSAT_API void synsat_set_proof_enabled(SynsatHandle* handle, int enabled);
SYNSAT_API void synsat_set_limits(SynsatHandle* handle, uint64_t conflict_limit, uint64_t propagation_limit);
SYNSAT_API int synsat_solve(SynsatHandle* handle, const int* assumptions, size_t count);
SYNSAT_API size_t synsat_copy_model(SynsatHandle* handle, int* output, size_t capacity);
SYNSAT_API size_t synsat_copy_proof(SynsatHandle* handle, char* output, size_t capacity);
SYNSAT_API int synsat_get_stats(SynsatHandle* handle, SynsatStats* output);
SYNSAT_API int synsat_variable_count(SynsatHandle* handle);
SYNSAT_API int synsat_clause_count(SynsatHandle* handle);
SYNSAT_API void synsat_interrupt(SynsatHandle* handle);
SYNSAT_API void synsat_clear_interrupt(SynsatHandle* handle);

#ifdef __cplusplus
}
#endif

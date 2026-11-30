"""PySAT-shaped ctypes bridge for the experimental in-house CDCL engine.

Build the sibling CMake project first. Set SYNSAT_LIBRARY to the produced shared
library when it is outside the default build directories.
"""

from __future__ import annotations

import ctypes
import functools
import os
from pathlib import Path


class _Stats(ctypes.Structure):
    _fields_ = [(name, ctypes.c_uint64) for name in
                ("conflicts", "decisions", "propagations", "restarts", "learned", "deleted",
                 "reason_uses", "watcher_blocker_hits", "watcher_visits",
                 "watcher_clause_fetches", "watcher_stale_entries", "watcher_relocations",
                 "binary_visits", "binary_propagations", "binary_conflicts",
                 "learned_literals_before_minimization", "learned_literals_removed",
                 "garbage_collections", "clauses_relocated", "watcher_clause_remaps",
                 "binary_clause_remaps", "long_clause_literal_scans", "learned_lbd_updates",
                 "subsumed_clauses", "binary_clauses_simplified")]


_ROLES = {"unknown": 0, "operation": 1, "selector": 2, "value": 3, "argument": 4, "read": 5, "auxiliary": 6}
_POLICIES = {"lbd": 0, "size": 1, "scope": 2, "tiered-lbd": 3}
_RESTARTS = {"geometric": 0, "luby": 1, "dynamic-lbd": 2}
_MAX_VARIABLE = 1 << (8 * ctypes.sizeof(ctypes.c_int) - 2)


def _literal_array(values):
    literals = []
    for value in values:
        literal = int(value)
        if not -_MAX_VARIABLE <= literal <= _MAX_VARIABLE:
            raise ValueError("SynSat literal exceeds the supported watch index range")
        if literal:
            literals.append(literal)
    return (ctypes.c_int * len(literals))(*literals), len(literals)


def _find_library() -> Path:
    explicit = os.environ.get("SYNSAT_LIBRARY")
    if explicit:
        return Path(explicit).expanduser().resolve()
    root = Path(__file__).resolve().parent / "build"
    candidates = [root / "synsat.dll", root / "Release" / "synsat.dll",
                 root / "libsynsat.so", root / "libsynsat.dylib",
                 root / "Release" / "libsynsat.dylib"]
    for path in candidates:
        if path.is_file():
            return path
    raise FileNotFoundError("synsat shared library is not built; see experimental_cdcl/README.md")


@functools.lru_cache(maxsize=None)
def _load_library():
    # Cached: cube_search creates many solvers, and each previously re-ran the
    # library lookup and all argtypes assignments.
    library = ctypes.CDLL(str(_find_library()))
    handle = ctypes.c_void_p
    library.synsat_create.argtypes = [ctypes.c_int]
    library.synsat_create.restype = handle
    library.synsat_destroy.argtypes = [handle]
    library.synsat_add_clause.argtypes = [handle, ctypes.POINTER(ctypes.c_int), ctypes.c_size_t]
    library.synsat_add_clause.restype = ctypes.c_int
    library.synsat_set_variable_scope.argtypes = [handle, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int]
    library.synsat_set_reduce_interval.argtypes = [handle, ctypes.c_uint64]
    library.synsat_set_restart_policy.argtypes = [handle, ctypes.c_int]
    library.synsat_set_synthesis_branching.argtypes = [handle, ctypes.c_int]
    library.synsat_set_clause_subsumption.argtypes = [handle, ctypes.c_int]
    library.synsat_set_binary_implication_simplification.argtypes = [handle, ctypes.c_int]
    library.synsat_set_blocking_literals.argtypes = [handle, ctypes.c_int]
    library.synsat_set_clause_minimization.argtypes = [handle, ctypes.c_int]
    library.synsat_set_proof_enabled.argtypes = [handle, ctypes.c_int]
    library.synsat_set_limits.argtypes = [handle, ctypes.c_uint64, ctypes.c_uint64]
    library.synsat_solve.argtypes = [handle, ctypes.POINTER(ctypes.c_int), ctypes.c_size_t]
    library.synsat_solve.restype = ctypes.c_int
    library.synsat_copy_model.argtypes = [handle, ctypes.POINTER(ctypes.c_int), ctypes.c_size_t]
    library.synsat_copy_model.restype = ctypes.c_size_t
    library.synsat_copy_proof.argtypes = [handle, ctypes.POINTER(ctypes.c_char), ctypes.c_size_t]
    library.synsat_copy_proof.restype = ctypes.c_size_t
    library.synsat_get_stats.argtypes = [handle, ctypes.POINTER(_Stats)]
    library.synsat_get_stats.restype = ctypes.c_int
    library.synsat_variable_count.argtypes = [handle]
    library.synsat_variable_count.restype = ctypes.c_int
    library.synsat_clause_count.argtypes = [handle]
    library.synsat_clause_count.restype = ctypes.c_int
    library.synsat_interrupt.argtypes = [handle]
    library.synsat_clear_interrupt.argtypes = [handle]
    return library


class SynSatSolver:
    """Incremental native solver with the small interface used by cube_search.py."""

    def __init__(self, bootstrap_with=(), *, pool=None, reduce_policy="lbd",
                 reduce_interval=2000, n_inputs=None, blocking_literals=False,
                 clause_minimization=True, restart_policy="geometric",
                 synthesis_branching=False, clause_subsumption=False,
                 binary_implication_simplification=False, name=None):
        del name
        restart = _RESTARTS.get(str(restart_policy).lower())
        if restart is None:
            raise ValueError(f"unknown restart policy: {restart_policy}")
        # An unknown reduce policy used to fall back to "lbd" silently while an
        # unknown restart policy raised; both now raise.
        self._policy = _POLICIES.get(str(reduce_policy).lower())
        if self._policy is None:
            raise ValueError(f"unknown reduce policy: {reduce_policy}")
        self._lib = _load_library()
        self._handle = self._lib.synsat_create(self._policy)
        if not self._handle:
            raise RuntimeError("synsat_create failed")
        self._lib.synsat_set_reduce_interval(self._handle, max(1, int(reduce_interval)))
        self._lib.synsat_set_restart_policy(self._handle, restart)
        self._lib.synsat_set_synthesis_branching(self._handle, bool(synthesis_branching))
        self._lib.synsat_set_clause_subsumption(self._handle, bool(clause_subsumption))
        self._lib.synsat_set_binary_implication_simplification(
            self._handle, bool(binary_implication_simplification))
        self._lib.synsat_set_blocking_literals(self._handle, bool(blocking_literals))
        self._lib.synsat_set_clause_minimization(self._handle, bool(clause_minimization))
        self._pool = pool
        self._n_inputs = None if n_inputs is None else max(0, int(n_inputs))
        self._scope_top = 0
        self._model = None
        self._closed = False
        self._limits = (0, 0)
        self._sync_scopes()
        self.append_formula(bootstrap_with)

    def _scope_for(self, variable):
        if self._pool is None:
            return (0, -1, -1)
        try:
            item = self._pool.obj(variable)
        except (KeyError, TypeError, ValueError):
            return (6, -1, -1)
        if isinstance(item, tuple) and len(item) == 2 and isinstance(item[0], int) and item[1] in ("and", "or", "not"):
            return (1, item[0], -1)
        if isinstance(item, tuple) and len(item) == 3 and isinstance(item[0], int) and item[1] in (0, 1):
            return (2, item[0], -1)
        if isinstance(item, tuple) and len(item) == 3 and item[0] == "val":
            gate = item[2] if self._n_inputs is None or item[2] >= self._n_inputs else -1
            return (3, gate, item[1])
        if isinstance(item, tuple) and len(item) == 4 and item[0] == "arg":
            return (4, item[2], item[1])
        if isinstance(item, tuple) and len(item) == 3 and item[0] == "v":
            wire = item[1]
            gate = wire if self._n_inputs is None or wire >= self._n_inputs else -1
            return (3, gate, item[2])
        if isinstance(item, tuple) and len(item) == 3 and item[0] == "c":
            return (1, item[1], -1)
        if isinstance(item, tuple) and item and item[0] in ("uses", "repeat"):
            gate = item[1] if len(item) > 1 and isinstance(item[1], int) else -1
            return (5, gate, -1)
        return (6, -1, -1)

    def _sync_scopes(self):
        top = int(getattr(self._pool, "top", 0)) if self._pool is not None else 0
        for variable in range(self._scope_top + 1, top + 1):
            role, gate, row = self._scope_for(variable)
            self._lib.synsat_set_variable_scope(self._handle, variable, role, gate, row)
        self._scope_top = max(self._scope_top, top)

    def append_formula(self, clauses):
        for clause in clauses:
            self.add_clause(clause)

    def add_clause(self, clause):
        # Some encoders allocate row variables lazily while yielding clauses.
        self._sync_scopes()
        self._model = None
        array, count = _literal_array(clause)
        if not self._lib.synsat_add_clause(self._handle, array, count):
            # False means the permanent formula has become inconsistent.
            return False
        return True

    def solve(self, assumptions=()):
        self._sync_scopes()
        array, count = _literal_array(assumptions)
        self._lib.synsat_set_limits(self._handle, *self._limits)
        result = self._lib.synsat_solve(self._handle, array, count)
        if result == 10:
            count = self._lib.synsat_variable_count(self._handle)
            output = (ctypes.c_int * count)() if count else None
            self._lib.synsat_copy_model(self._handle, output, count)
            self._model = list(output) if output else []
            return True
        self._model = None
        if result == 20:
            return False
        return None

    def solve_limited(self, assumptions=(), expect_interrupt=False):
        del expect_interrupt
        return self.solve(assumptions)

    def get_model(self):
        return self._model

    def accum_stats(self):
        stats = _Stats()
        self._lib.synsat_get_stats(self._handle, ctypes.byref(stats))
        return {name: int(getattr(stats, name)) for name, _ in stats._fields_}

    def set_proof_enabled(self, enabled=True):
        self._lib.synsat_set_proof_enabled(self._handle, bool(enabled))

    def get_proof(self):
        required = int(self._lib.synsat_copy_proof(self._handle, None, 0))
        if required <= 1:
            return []
        output = ctypes.create_string_buffer(required)
        self._lib.synsat_copy_proof(self._handle, output, required)
        return output.value.decode("ascii").splitlines()

    def nof_vars(self):
        return int(self._lib.synsat_variable_count(self._handle))

    def nof_clauses(self):
        return int(self._lib.synsat_clause_count(self._handle))

    def interrupt(self):
        self._lib.synsat_interrupt(self._handle)

    def clear_interrupt(self):
        self._lib.synsat_clear_interrupt(self._handle)

    def set_conf_budget(self, budget):
        self._limits = (max(0, int(budget)), self._limits[1])

    def set_prop_budget(self, budget):
        self._limits = (self._limits[0], max(0, int(budget)))

    def delete(self):
        if not getattr(self, "_closed", True):
            self._lib.synsat_destroy(self._handle)
            self._closed = True

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.delete()
        return False

    def __del__(self):
        self.delete()

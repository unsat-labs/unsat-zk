"""Z3 Prime-Field R1CS Formal Verification Engine.

Combines Picus-style sound static uniqueness propagation with exact Z3
finite-field (F_p) twin-witness solving and independent Python ``mod p``
witness verification to prove or refute:

  1. **Output Determinism (CRITICAL):** Whether fixing all inputs uniquely forces
     every circuit output across all R1CS constraints.
  2. **Field Aliasing (CRITICAL):** Whether a bit-decomposition with ``2^n >= p``
     (such as ``Num2Bits(254)`` over BN254) admits two distinct valid binary
     witnesses for the same input field element ``x == x + p (mod p)``.
  3. **Strong Witness Uniqueness (MEDIUM):** Whether internal signals remain
     malleable while inputs and outputs stay fixed.
  4. **Semantic Comparator Domain Bounds (CRITICAL):** Delegated to
     ``unsat_zk.comparators`` to prove whether bit-bounded comparators
     (``LessThan``, ``GreaterThan``, etc.) can wrap around over ``F_p``.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from enum import Enum
import json
import math
import time
from typing import Any, Mapping, Sequence

import z3

from unsat_zk.r1cs import BN254_SCALAR_FIELD, CircuitIR, R1CSConstraint, SignalKind


# ---------------------------------------------------------------------------
# Unified Report Data Models
# ---------------------------------------------------------------------------
class VerificationStatus(str, Enum):
    PROVEN_STRONG_UNIQUE = "PROVEN_STRONG_UNIQUE"
    PROVEN_DETERMINISTIC = "PROVEN_DETERMINISTIC"
    WEAK_MALLEABLE_INTERNAL = "WEAK_MALLEABLE_INTERNAL"
    VULNERABLE_NONDETERMINISTIC = "VULNERABLE_NONDETERMINISTIC"
    VULNERABLE_ALIASING = "VULNERABLE_ALIASING"
    VULNERABLE_UNBOUNDED_COMPARATOR = "VULNERABLE_UNBOUNDED_COMPARATOR"
    UNKNOWN_TIMEOUT = "UNKNOWN_TIMEOUT"
    INCONCLUSIVE_O1_WIRE_ELIMINATED = "INCONCLUSIVE_O1_WIRE_ELIMINATED"
    SKIPPED_CUSTOM_GATES_NON_R1CS = "SKIPPED_CUSTOM_GATES_NON_R1CS"


class Severity(str, Enum):
    CRITICAL = "CRITICAL"
    HIGH = "HIGH"
    MEDIUM = "MEDIUM"
    LOW = "LOW"
    INFO = "INFO"


@dataclass(frozen=True)
class Counterexample:
    """Concrete R1CS witness pair (or single wrap-around witness) verified mod p."""

    field_prime: str
    shared_inputs: dict[str, str]
    witness_1: dict[str, str]
    witness_2: dict[str, str]
    differing_outputs: list[str]
    differing_internals: list[str]
    independently_verified_mod_p: bool

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class Finding:
    """Structured formal verification or static analysis finding."""

    finding_id: str
    rule_id: str
    severity: Severity
    title: str
    description: str
    affected_signals: list[str] = field(default_factory=list)
    recommendation: str = ""
    file_path: str = ""
    line_start: int = 1
    line_end: int = 1
    counterexample: Counterexample | None = None
    metadata: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "finding_id": self.finding_id,
            "rule_id": self.rule_id,
            "severity": self.severity.value,
            "title": self.title,
            "description": self.description,
            "affected_signals": list(self.affected_signals),
            "recommendation": self.recommendation,
            "file_path": self.file_path,
            "line_start": self.line_start,
            "line_end": self.line_end,
            "counterexample": self.counterexample.to_dict() if self.counterexample else None,
            "metadata": dict(self.metadata),
        }


@dataclass
class VerificationReport:
    """Complete formal verification report for one circuit."""

    target_name: str
    target_path: str
    field_prime: str
    status: VerificationStatus
    num_signals: int
    num_constraints: int
    num_inputs: int
    num_outputs: int
    solve_time_sec: float
    findings: list[Finding] = field(default_factory=list)
    summary: dict[str, Any] = field(default_factory=dict)
    timestamp_utc: str = field(
        default_factory=lambda: datetime.now(timezone.utc).isoformat()
    )

    @property
    def is_vulnerable(self) -> bool:
        return self.status in {
            VerificationStatus.VULNERABLE_NONDETERMINISTIC,
            VerificationStatus.VULNERABLE_ALIASING,
            VerificationStatus.VULNERABLE_UNBOUNDED_COMPARATOR,
        }

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": "1.0.0",
            "tool": "unsat-zk",
            "target_name": self.target_name,
            "target_path": self.target_path,
            "field_prime": self.field_prime,
            "status": self.status.value,
            "is_vulnerable": self.is_vulnerable,
            "metrics": {
                "num_signals": self.num_signals,
                "num_constraints": self.num_constraints,
                "num_inputs": self.num_inputs,
                "num_outputs": self.num_outputs,
                "solve_time_sec": round(self.solve_time_sec, 4),
            },
            "summary": dict(self.summary),
            "findings": [f.to_dict() for f in self.findings],
            "timestamp_utc": self.timestamp_utc,
        }

    def to_json(self, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent)


# ---------------------------------------------------------------------------
# Prime Field Math & Independent Python Witness Verifier
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin / trial-division primality check."""
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def normalize_coeff(coeff: int, prime: int) -> int:
    """Normalize coefficient into balanced signed range ``(-p/2, p/2]``."""
    c = int(coeff) % prime
    if c > prime // 2:
        c -= prime
    return c


def eval_linear_comb_mod_p(
    terms: Mapping[int, int],
    witness: Sequence[int],
    prime: int,
) -> int:
    acc = 0
    for sig_id, coeff in terms.items():
        acc = (acc + coeff * witness[sig_id]) % prime
    return acc


def verify_r1cs_witness_mod_p(
    constraints: Sequence[tuple[Mapping[int, int], Mapping[int, int], Mapping[int, int]]],
    witness: Sequence[int],
    prime: int,
) -> tuple[bool, int | None]:
    """Independently verify every R1CS constraint in exact Python ``mod p`` arithmetic."""
    if not witness or witness[0] != 1:
        return False, -1
    for val in witness:
        if not (0 <= val < prime):
            return False, -1
    for idx, (a, b, c) in enumerate(constraints):
        av = eval_linear_comb_mod_p(a, witness, prime)
        bv = eval_linear_comb_mod_p(b, witness, prime)
        cv = eval_linear_comb_mod_p(c, witness, prime)
        if (av * bv - cv) % prime != 0:
            return False, idx
    return True, None


# ---------------------------------------------------------------------------
# Z3 Prime-Field Backend
# ---------------------------------------------------------------------------
@dataclass
class EncodedWitness:
    tag: str
    vars: list[z3.ArithRef]


class Z3FiniteFieldBackend:
    """Exact prime-field ``F_p`` R1CS encoder and Z3 solver wrapper."""

    def __init__(
        self,
        prime: int = BN254_SCALAR_FIELD,
        timeout_ms: int = 30_000,
        boolean_signal_ids: set[int] | None = None,
        ctx: z3.Context | None = None,
    ) -> None:
        if prime < 3 or not is_prime(prime):
            raise ValueError(f"Field modulus must be an odd prime >= 3, got {prime}")
        self.prime = int(prime)
        self.timeout_ms = int(timeout_ms)
        self.boolean_signal_ids: set[int] = set(boolean_signal_ids or ())
        self.ctx: z3.Context = z3.Context() if ctx is None else ctx
        self._q_counter = 0

    def _fresh_q(self, tag: str) -> z3.ArithRef:
        self._q_counter += 1
        return z3.Int(f"q_{tag}_{self._q_counter}", ctx=self.ctx)

    def create_solver(self, timeout_ms: int | None = None) -> z3.Solver:
        s = z3.Solver(ctx=self.ctx)
        s.set("timeout", self.timeout_ms if timeout_ms is None else int(timeout_ms))
        return s

    def allocate_witness(
        self,
        solver: z3.Solver,
        num_signals: int,
        signal_names: Sequence[str],
        tag: str,
        shared_vars: Mapping[int, z3.ArithRef] | None = None,
    ) -> EncodedWitness:
        shared = shared_vars or {}
        w_vars: list[z3.ArithRef] = []
        for idx in range(num_signals):
            if idx == 0:
                w_vars.append(z3.IntVal(1, ctx=self.ctx))
            elif idx in shared:
                w_vars.append(shared[idx])
            else:
                v = z3.Int(f"{tag}_{idx}_{signal_names[idx]}", ctx=self.ctx)
                if idx in self.boolean_signal_ids:
                    solver.add(v >= 0, v <= 1)
                else:
                    solver.add(v >= 0, v < self.prime)
                w_vars.append(v)
        return EncodedWitness(tag=tag, vars=w_vars)

    def _build_lc_and_bounds(
        self,
        terms: Mapping[int, int],
        w_vars: Sequence[z3.ArithRef],
    ) -> tuple[z3.ArithRef, int, int, bool, int]:
        p = self.prime
        expr_terms: list[Any] = []
        const_val = 0
        min_v = 0
        max_v = 0
        has_var = False

        for sig_id, raw_coeff in terms.items():
            c = normalize_coeff(raw_coeff, p)
            if c == 0:
                continue
            if sig_id == 0:
                const_val += c
            else:
                has_var = True
                hi = 1 if sig_id in self.boolean_signal_ids else (p - 1)
                if c == 1:
                    expr_terms.append(w_vars[sig_id])
                    max_v += hi
                elif c == -1:
                    expr_terms.append(-w_vars[sig_id])
                    min_v -= hi
                else:
                    expr_terms.append(c * w_vars[sig_id])
                    if c > 0:
                        max_v += c * hi
                    else:
                        min_v += c * hi

        min_v += const_val
        max_v += const_val

        if not has_var:
            return z3.IntVal(const_val, ctx=self.ctx), const_val, const_val, True, const_val % p

        if const_val != 0:
            expr_terms.append(z3.IntVal(const_val, ctx=self.ctx))
        expr = expr_terms[0] if len(expr_terms) == 1 else z3.Sum(expr_terms)
        return expr, min_v, max_v, False, 0

    def _extract_single_wire_minus_const(
        self, terms: Mapping[int, int]
    ) -> tuple[int, int] | None:
        p = self.prime
        non_const = [(sid, normalize_coeff(c, p)) for sid, c in terms.items() if sid != 0 and (c % p) != 0]
        if len(non_const) != 1:
            return None
        sid, coeff = non_const[0]
        if coeff not in (1, -1):
            return None
        d = terms.get(0, 0) % p
        root = (-d * coeff) % p
        return sid, root

    def _add_zero_mod_p(
        self,
        solver: z3.Solver,
        terms: Mapping[int, int],
        w_vars: Sequence[z3.ArithRef],
        tag: str,
    ) -> z3.BoolRef:
        single = self._extract_single_wire_minus_const(terms)
        if single is not None:
            sid, root = single
            return w_vars[sid] == root

        expr, min_v, max_v, is_const, c_mod = self._build_lc_and_bounds(terms, w_vars)
        if is_const:
            return z3.BoolVal(c_mod == 0, ctx=self.ctx)

        p = self.prime
        q_min = math.ceil(min_v / p)
        q_max = math.floor(max_v / p)
        if q_min == 0 and q_max == 0:
            return expr == 0
        q = self._fresh_q(tag)
        solver.add(q >= q_min, q <= q_max)
        return expr == q * p

    def _propagate_tight_linear_bounds(
        self,
        solver: z3.Solver,
        lin_terms: Mapping[int, int],
        w_vars: Sequence[z3.ArithRef],
    ) -> None:
        p = self.prime
        norm = {sid: normalize_coeff(raw_c, p) for sid, raw_c in lin_terms.items() if normalize_coeff(raw_c, p) != 0}
        non_const = [(sid, c) for sid, c in norm.items() if sid != 0]
        if len(non_const) < 2:
            return
        const_c = norm.get(0, 0)
        for target_sid, target_c in non_const:
            if target_c not in (1, -1) or target_sid in self.boolean_signal_ids:
                continue
            sign = -target_c
            rhs_min = sign * const_c
            rhs_max = sign * const_c
            tight = True
            for sid, c in non_const:
                if sid == target_sid:
                    continue
                if sid not in self.boolean_signal_ids:
                    tight = False
                    break
                rc = sign * c
                if rc > 0:
                    rhs_max += rc
                else:
                    rhs_min += rc
            if tight and 0 <= rhs_min and rhs_max < p:
                solver.add(w_vars[target_sid] >= rhs_min, w_vars[target_sid] <= rhs_max)

    def add_r1cs_constraint(
        self,
        solver: z3.Solver,
        a: Mapping[int, int],
        b: Mapping[int, int],
        c: Mapping[int, int],
        w_vars: Sequence[z3.ArithRef],
        tag: str,
        skip_general_quadratic: bool = False,
    ) -> None:
        p = self.prime
        a_expr, a_min, a_max, a_is_c, a_cmod = self._build_lc_and_bounds(a, w_vars)
        b_expr, b_min, b_max, b_is_c, b_cmod = self._build_lc_and_bounds(b, w_vars)
        c_expr, c_min, c_max, c_is_c, c_cmod = self._build_lc_and_bounds(c, w_vars)

        # Case 1: Zero-product A * B == 0 (mod p) -> integral-domain split
        if c_is_c and c_cmod == 0:
            cond_a = self._add_zero_mod_p(solver, a, w_vars, f"{tag}_za")
            cond_b = self._add_zero_mod_p(solver, b, w_vars, f"{tag}_zb")
            solver.add(z3.Or(cond_a, cond_b))
            return

        # Case 2: Boolean idempotency b * b == b (mod p)
        a_s = self._extract_single_wire_minus_const(a)
        b_s = self._extract_single_wire_minus_const(b)
        c_s = self._extract_single_wire_minus_const(c)
        if a_s is not None and b_s is not None and c_s is not None and a_s == b_s == c_s and a_s[1] == 0:
            sid = a_s[0]
            if ((a.get(sid, 0) % p) * (b.get(sid, 0) % p) - (c.get(sid, 0) % p)) % p == 0:
                solver.add(z3.Or(w_vars[sid] == 0, w_vars[sid] == 1))
                return

        # Case 3: Linear constraint -> pure bounded QF_LIA
        if a_is_c or b_is_c:
            lin_terms: dict[int, int] = {}
            if a_is_c:
                for sid, coeff in b.items():
                    lin_terms[sid] = (lin_terms.get(sid, 0) + a_cmod * coeff) % p
            else:
                for sid, coeff in a.items():
                    lin_terms[sid] = (lin_terms.get(sid, 0) + b_cmod * coeff) % p
            for sid, coeff in c.items():
                lin_terms[sid] = (lin_terms.get(sid, 0) - coeff) % p
            solver.add(self._add_zero_mod_p(solver, lin_terms, w_vars, f"{tag}_lin"))
            self._propagate_tight_linear_bounds(solver, lin_terms, w_vars)
            return

        # Case 4: General quadratic constraint A * B - C == q * p
        if skip_general_quadratic:
            return
        q = self._fresh_q(f"{tag}_quad")
        prod_corners = (a_min * b_min, a_min * b_max, a_max * b_min, a_max * b_max)
        lhs_min = min(prod_corners) - c_max
        lhs_max = max(prod_corners) - c_min
        q_min = math.ceil(lhs_min / p)
        q_max = math.floor(lhs_max / p)
        solver.add(q >= q_min, q <= q_max)
        solver.add(a_expr * b_expr - c_expr == q * p)

    def _build_lc_diff_zero_mod_p(
        self,
        solver: z3.Solver,
        terms: Mapping[int, int],
        w1_vars: Sequence[z3.ArithRef],
        w2_vars: Sequence[z3.ArithRef],
        shared_signal_ids: set[int],
        tag: str,
    ) -> z3.BoolRef:
        p = self.prime
        unshared = [
            (sid, normalize_coeff(c, p))
            for sid, c in terms.items()
            if sid != 0 and (c % p) != 0 and sid not in shared_signal_ids
        ]
        if not unshared:
            return z3.BoolVal(True, ctx=self.ctx)
        if len(unshared) == 1:
            sid, _ = unshared[0]
            return w1_vars[sid] == w2_vars[sid]

        expr_terms: list[Any] = []
        min_v = 0
        max_v = 0
        for sid, c in unshared:
            diff = w1_vars[sid] - w2_vars[sid]
            expr_terms.append(c * diff if c != 1 else diff)
            bound = abs(c) * (p - 1)
            min_v -= bound
            max_v += bound
        expr = expr_terms[0] if len(expr_terms) == 1 else z3.Sum(expr_terms)
        q_min = math.ceil(min_v / p)
        q_max = math.floor(max_v / p)
        if q_min == 0 and q_max == 0:
            return expr == 0
        q = self._fresh_q(tag)
        solver.add(q >= q_min, q <= q_max)
        return expr == q * p

    def add_twin_integral_domain_lemmas(
        self,
        solver: z3.Solver,
        constraints: Sequence[tuple[Mapping[int, int], Mapping[int, int], Mapping[int, int]]],
        w1_vars: Sequence[z3.ArithRef],
        w2_vars: Sequence[z3.ArithRef],
        shared_signal_ids: set[int],
    ) -> None:
        p = self.prime
        for idx, (a, b, c) in enumerate(constraints):
            a_sids = {k for k, v in a.items() if k != 0 and (v % p) != 0}
            b_sids = {k for k, v in b.items() if k != 0 and (v % p) != 0}
            c_sids = {k for k, v in c.items() if k != 0 and (v % p) != 0}
            if not c_sids.issubset(shared_signal_ids):
                continue

            a_s = self._extract_single_wire_minus_const(a)
            b_s = self._extract_single_wire_minus_const(b)
            if a_s is not None and b_s is not None and a_s == b_s and a_s[1] == 0:
                sid = a_s[0]
                if sid not in shared_signal_ids:
                    solver.add(z3.Or(w1_vars[sid] == w2_vars[sid], w1_vars[sid] + w2_vars[sid] == p))
                    continue

            if a_sids and a_sids.issubset(shared_signal_ids) and not b_sids.issubset(shared_signal_ids):
                cond_a0 = self._add_zero_mod_p(solver, a, w1_vars, f"tc_{idx}_a0")
                cond_beq = self._build_lc_diff_zero_mod_p(
                    solver, b, w1_vars, w2_vars, shared_signal_ids, f"tc_{idx}_beq"
                )
                solver.add(z3.Or(cond_a0, cond_beq))

            if b_sids and b_sids.issubset(shared_signal_ids) and not a_sids.issubset(shared_signal_ids):
                cond_b0 = self._add_zero_mod_p(solver, b, w1_vars, f"tc_{idx}_b0")
                cond_aeq = self._build_lc_diff_zero_mod_p(
                    solver, a, w1_vars, w2_vars, shared_signal_ids, f"tc_{idx}_aeq"
                )
                solver.add(z3.Or(cond_b0, cond_aeq))


# ---------------------------------------------------------------------------
# Picus-Style Sound Static Uniqueness Propagation
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class AliasingSuspect:
    constraint_idx: int
    bit_signal_ids: list[int]
    bit_signal_names: list[str]
    num_bits: int
    source: str


@dataclass(frozen=True)
class StaticPropagationResult:
    known_unique_ids: list[int]
    unknown_output_ids: list[int]
    unknown_intermediate_ids: list[int]
    dangling_signal_ids: list[int]
    arrow_only_unconstrained_ids: list[int]
    boolean_signal_ids: list[int]
    aliasing_suspects: list[AliasingSuspect]
    fixpoint_iterations: int
    statically_proven_output_deterministic: bool
    statically_proven_strong_unique: bool


def _is_const_lc(lc: Mapping[int, int], prime: int) -> tuple[bool, int]:
    for sid, coeff in lc.items():
        if sid != 0 and (coeff % prime) != 0:
            return False, 0
    return True, lc.get(0, 0) % prime


def _lc_signals(lc: Mapping[int, int], prime: int) -> set[int]:
    return {sid for sid, coeff in lc.items() if sid != 0 and (coeff % prime) != 0}


def _detect_boolean_signals(ir: CircuitIR) -> set[int]:
    p = ir.field_prime
    bools: set[int] = set()
    for c in ir.constraints:
        c_const, c_val = _is_const_lc(c.c, p)
        if c_const and c_val == 0:
            sa = _lc_signals(c.a, p)
            sb = _lc_signals(c.b, p)
            if len(sa) == 1 and sa == sb:
                sid = next(iter(sa))
                ca, da = c.a[sid] % p, c.a.get(0, 0) % p
                cb, db = c.b[sid] % p, c.b.get(0, 0) % p
                ra = (-da * pow(ca, -1, p)) % p
                rb = (-db * pow(cb, -1, p)) % p
                if {ra, rb} == {0, 1}:
                    bools.add(sid)
        sa, sb, sc = _lc_signals(c.a, p), _lc_signals(c.b, p), _lc_signals(c.c, p)
        if len(sa) == 1 and sa == sb == sc:
            sid = next(iter(sa))
            if (c.a.get(0, 0) % p == 0) and (c.b.get(0, 0) % p == 0) and (c.c.get(0, 0) % p == 0):
                ca, cb, cc = c.a[sid] % p, c.b[sid] % p, c.c[sid] % p
                if (ca * cb - cc) % p == 0:
                    bools.add(sid)
    return bools


def _constraint_as_linear_zero(c: R1CSConstraint, prime: int) -> dict[int, int] | None:
    a_const, a_val = _is_const_lc(c.a, prime)
    b_const, b_val = _is_const_lc(c.b, prime)
    if not (a_const or b_const):
        return None
    lin: dict[int, int] = {}
    if a_const:
        for sid, coeff in c.b.items():
            lin[sid] = (lin.get(sid, 0) + a_val * coeff) % prime
    else:
        for sid, coeff in c.a.items():
            lin[sid] = (lin.get(sid, 0) + b_val * coeff) % prime
    for sid, coeff in c.c.items():
        lin[sid] = (lin.get(sid, 0) - coeff) % prime
    return {k: v for k, v in lin.items() if v != 0}


def run_static_propagation(
    ir: CircuitIR,
    extra_known_ids: set[int] | None = None,
) -> StaticPropagationResult:
    p = ir.field_prime
    ref_counts: dict[int, int] = {s.sig_id: 0 for s in ir.signals}
    for c in ir.constraints:
        for sid in c.referenced_signals(p):
            ref_counts[sid] += 1

    dangling_ids = [
        s.sig_id
        for s in ir.signals
        if s.kind in (SignalKind.OUTPUT, SignalKind.INTERMEDIATE) and ref_counts[s.sig_id] == 0
    ]
    boolean_ids = _detect_boolean_signals(ir)

    known: set[int] = {0} | set(ir.input_ids) | set(extra_known_ids or ())
    aliasing_suspects: dict[int, AliasingSuspect] = {}
    iters = 0

    while True:
        iters += 1
        changed = False
        for c_idx, c in enumerate(ir.constraints):
            lin = _constraint_as_linear_zero(c, p)
            if lin is not None:
                unknowns = [sid for sid in lin if sid != 0 and sid not in known]
                if len(unknowns) == 1:
                    known.add(unknowns[0])
                    changed = True
                    continue

                if len(unknowns) >= 2 and all(u in boolean_ids for u in unknowns):
                    k = len(unknowns)
                    for scale in (1, p - 1):
                        scaled_coeffs = [(u, (lin[u] * scale) % p) for u in unknowns]
                        vals = [cv for _, cv in scaled_coeffs]
                        # Sound Distinct-Powers-of-2 Uniqueness Theorem:
                        # If unknown boolean signals carry distinct exact powers of 2
                        # (even with gaps from circom --O1 bit elimination, e.g. AliasCheck)
                        # and sum(coeffs) < p, binary representation over [0, p) is strictly unique!
                        if all(v > 0 and (v & (v - 1)) == 0 for v in vals) and len(set(vals)) == k:
                            ordered_bits = [u for u, _ in sorted(scaled_coeffs, key=lambda pair: pair[1])]
                            if sum(vals) < p:
                                for u in ordered_bits:
                                    known.add(u)
                                changed = True
                            else:
                                aliasing_suspects[c_idx] = AliasingSuspect(
                                    constraint_idx=c_idx,
                                    bit_signal_ids=ordered_bits,
                                    bit_signal_names=[ir.signal_name(u) for u in ordered_bits],
                                    num_bits=max(v.bit_length() for v in vals),
                                    source=c.source,
                                )
                            break
                continue

            sa = _lc_signals(c.a, p)
            sb = _lc_signals(c.b, p)
            sc = _lc_signals(c.c, p)
            if sa.issubset(known) and sb.issubset(known):
                c_unk = [u for u in sc if u not in known]
                if len(c_unk) == 1:
                    known.add(c_unk[0])
                    changed = True

        if not changed:
            break

    unknown_outputs = [sid for sid in ir.output_ids if sid not in known]
    unknown_internals = [sid for sid in ir.intermediate_ids if sid not in known]
    arrow_unconstrained = sorted(sid for sid in ir.arrow_only_signals if sid not in known)

    return StaticPropagationResult(
        known_unique_ids=sorted(known),
        unknown_output_ids=unknown_outputs,
        unknown_intermediate_ids=unknown_internals,
        dangling_signal_ids=dangling_ids,
        arrow_only_unconstrained_ids=arrow_unconstrained,
        boolean_signal_ids=sorted(boolean_ids),
        aliasing_suspects=list(aliasing_suspects.values()),
        fixpoint_iterations=iters,
        statically_proven_output_deterministic=(len(unknown_outputs) == 0),
        statically_proven_strong_unique=(len(unknown_outputs) == 0 and len(unknown_internals) == 0),
    )


# ---------------------------------------------------------------------------
# Twin-Witness Z3 Prover
# ---------------------------------------------------------------------------
def _extract_witness_values(
    model: z3.ModelRef,
    w_vars: Sequence[z3.ArithRef],
    prime: int,
) -> list[int]:
    vals: list[int] = [1]
    for idx in range(1, len(w_vars)):
        ev = model.eval(w_vars[idx], model_completion=True)
        vals.append(int(ev.as_long()) % prime)
    return vals


def _build_counterexample(
    ir: CircuitIR,
    w1_vals: Sequence[int],
    w2_vals: Sequence[int],
) -> Counterexample:
    p = ir.field_prime
    c_tuples = ir.constraint_tuples()
    ok1, _ = verify_r1cs_witness_mod_p(c_tuples, w1_vals, p)
    ok2, _ = verify_r1cs_witness_mod_p(c_tuples, w2_vals, p)
    inputs_same = all(w1_vals[sid] == w2_vals[sid] for sid in ir.input_ids)

    return Counterexample(
        field_prime=str(p),
        shared_inputs={ir.signal_name(sid): str(w1_vals[sid]) for sid in ir.input_ids},
        witness_1={s.name: str(w1_vals[s.sig_id]) for s in ir.signals if s.sig_id != 0},
        witness_2={s.name: str(w2_vals[s.sig_id]) for s in ir.signals if s.sig_id != 0},
        differing_outputs=[ir.signal_name(sid) for sid in ir.output_ids if w1_vals[sid] != w2_vals[sid]],
        differing_internals=[
            ir.signal_name(sid) for sid in ir.intermediate_ids if w1_vals[sid] != w2_vals[sid]
        ],
        independently_verified_mod_p=bool(ok1 and ok2 and inputs_same),
    )


def _run_twin_witness_query(
    ir: CircuitIR,
    static_res: StaticPropagationResult,
    target_diff_ids: Sequence[int],
    timeout_ms: int,
    extra_shared_ids: set[int] | None = None,
) -> tuple[str, Counterexample | None, float]:
    t0 = time.perf_counter()
    backend = Z3FiniteFieldBackend(
        prime=ir.field_prime,
        timeout_ms=timeout_ms,
        boolean_signal_ids=set(static_res.boolean_signal_ids),
    )
    solver = backend.create_solver(timeout_ms=timeout_ms)
    shared_ids = set(static_res.known_unique_ids) | (extra_shared_ids or set())
    sig_names = [s.name for s in ir.signals]

    w1 = backend.allocate_witness(solver, ir.num_signals, sig_names, tag="w1")
    shared_map = {sid: w1.vars[sid] for sid in shared_ids if sid != 0}
    w2 = backend.allocate_witness(
        solver, ir.num_signals, sig_names, tag="w2", shared_vars=shared_map
    )

    c_tuples = ir.constraint_tuples()
    shared_with_one = shared_ids | {0}
    diff_exprs = [w1.vars[sid] != w2.vars[sid] for sid in target_diff_ids if sid not in shared_ids]
    if not diff_exprs:
        return "unsat", None, time.perf_counter() - t0

    # Sound Linear + Integral-Domain Lemma Fast-Path (QF_LIA relaxation)
    def _is_nonconst(side: dict[int, int]) -> bool:
        return any(k != 0 and (v % ir.field_prime) != 0 for k, v in side.items())

    has_general_quad = any(_is_nonconst(a) and _is_nonconst(b) and _is_nonconst(c) for a, b, c in c_tuples)
    if has_general_quad:
        lin_solver = backend.create_solver(timeout_ms=min(500, timeout_ms))
        lin_w1 = backend.allocate_witness(lin_solver, ir.num_signals, sig_names, tag="lw1")
        lin_shared = {sid: lin_w1.vars[sid] for sid in shared_ids if sid != 0}
        lin_w2 = backend.allocate_witness(
            lin_solver, ir.num_signals, sig_names, tag="lw2", shared_vars=lin_shared
        )
        for idx, (a, b, c) in enumerate(c_tuples):
            backend.add_r1cs_constraint(
                lin_solver, a, b, c, lin_w1.vars, tag=f"lw1_c{idx}", skip_general_quadratic=True
            )
            backend.add_r1cs_constraint(
                lin_solver, a, b, c, lin_w2.vars, tag=f"lw2_c{idx}", skip_general_quadratic=True
            )
        backend.add_twin_integral_domain_lemmas(lin_solver, c_tuples, lin_w1.vars, lin_w2.vars, shared_ids)
        lin_diffs = [lin_w1.vars[sid] != lin_w2.vars[sid] for sid in target_diff_ids if sid not in shared_ids]
        lin_solver.add(z3.Or(*lin_diffs))
        if lin_solver.check() == z3.unsat:
            return "unsat", None, time.perf_counter() - t0

    for idx, (a, b, c) in enumerate(c_tuples):
        backend.add_r1cs_constraint(solver, a, b, c, w1.vars, tag=f"w1_c{idx}")
        active_sids = (
            {k for k, v in a.items() if v % ir.field_prime != 0}
            | {k for k, v in b.items() if v % ir.field_prime != 0}
            | {k for k, v in c.items() if v % ir.field_prime != 0}
        )
        if not active_sids.issubset(shared_with_one):
            backend.add_r1cs_constraint(solver, a, b, c, w2.vars, tag=f"w2_c{idx}")

    backend.add_twin_integral_domain_lemmas(solver, c_tuples, w1.vars, w2.vars, shared_ids)
    solver.add(z3.Or(*diff_exprs))

    # Sound Fast-Path for 2^k >= p Field Aliasing Suspects (e.g., BN254 Num2Bits(254))
    target_set = set(target_diff_ids)
    for susp in static_res.aliasing_suspects:
        if not any(bid in target_set for bid in susp.bit_signal_ids):
            continue
        k = susp.num_bits
        max_x = (1 << k) - ir.field_prime - 1
        probe_xs = [0] + ([1] if max_x >= 1 else []) + ([max_x] if max_x >= 2 else [])
        for x_val in probe_xs:
            alias_val = x_val + ir.field_prime
            solver.push()
            for bit_pos, bid in enumerate(susp.bit_signal_ids):
                solver.add(w1.vars[bid] == ((x_val >> bit_pos) & 1))
                solver.add(w2.vars[bid] == ((alias_val >> bit_pos) & 1))
            if solver.check() == z3.sat:
                m = solver.model()
                w1_vals = _extract_witness_values(m, w1.vars, ir.field_prime)
                w2_vals = _extract_witness_values(m, w2.vars, ir.field_prime)
                ce = _build_counterexample(ir, w1_vals, w2_vals)
                solver.pop()
                if ce.independently_verified_mod_p:
                    return "sat", ce, time.perf_counter() - t0
            else:
                solver.pop()

    res = solver.check()
    elapsed = time.perf_counter() - t0
    if res == z3.sat:
        m = solver.model()
        w1_vals = _extract_witness_values(m, w1.vars, ir.field_prime)
        w2_vals = _extract_witness_values(m, w2.vars, ir.field_prime)
        ce = _build_counterexample(ir, w1_vals, w2_vals)
        return "sat", ce, elapsed
    return str(res), None, elapsed


def verify_circuit(
    ir: CircuitIR,
    *,
    target_path: str = "",
    check_strong_uniqueness: bool = True,
    check_comparators: bool = True,
    timeout_ms: int = 30_000,
) -> VerificationReport:
    """Run full static + Z3 formal verification on a ``CircuitIR``."""
    from unsat_zk.comparators import check_comparator_domain_bounds

    t_total = time.perf_counter()
    file_ref = target_path or str(ir.metadata.get("source_file", ir.name))

    # Guard 1: Circom 2.1+ `pragma custom_templates;` (Plonkish custom gates, non-R1CS)
    if ir.metadata.get("custom_templates_detected"):
        custom_files = list(ir.metadata.get("custom_templates_files", []))
        return VerificationReport(
            target_name=ir.name,
            target_path=file_ref,
            field_prime=str(ir.field_prime),
            status=VerificationStatus.SKIPPED_CUSTOM_GATES_NON_R1CS,
            num_signals=ir.num_signals,
            num_constraints=ir.num_constraints,
            num_inputs=len(ir.input_ids),
            num_outputs=len(ir.output_ids),
            solve_time_sec=time.perf_counter() - t_total,
            findings=[],
            summary={
                "critical_findings": 0,
                "high_findings": 0,
                "medium_findings": 0,
                "comparators_checked": 0,
                "comparators_vulnerable": 0,
                "comparators_proven_safe": 0,
                "custom_templates_files": custom_files,
                "diagnostic": (
                    "Skipped R1CS verification: circuit uses Circom 2.1+ `pragma custom_templates;` "
                    "(Plonkish custom gates, non-R1CS). Custom-gate templates emit stub R1CS constraints."
                ),
            },
        )

    # Guard 2: Pre-compiled `--O1`/`--O2` R1CS where top-level `main.*` I/O wires were eliminated
    if ir.metadata.get("o1_io_wire_eliminated"):
        elim_main = list(ir.metadata.get("eliminated_main_signals", []))
        header_overflow = bool(ir.metadata.get("header_io_exceeds_wires", False))
        return VerificationReport(
            target_name=ir.name,
            target_path=file_ref,
            field_prime=str(ir.field_prime),
            status=VerificationStatus.INCONCLUSIVE_O1_WIRE_ELIMINATED,
            num_signals=ir.num_signals,
            num_constraints=ir.num_constraints,
            num_inputs=len(ir.input_ids),
            num_outputs=len(ir.output_ids),
            solve_time_sec=time.perf_counter() - t_total,
            findings=[],
            summary={
                "critical_findings": 0,
                "high_findings": 0,
                "medium_findings": 0,
                "comparators_checked": 0,
                "comparators_vulnerable": 0,
                "comparators_proven_safe": 0,
                "eliminated_main_signals": elim_main[:32],
                "eliminated_main_signals_count": len(elim_main),
                "header_io_exceeds_wires": header_overflow,
                "diagnostic": (
                    "Inconclusive on pre-compiled --O1/--O2 R1CS: top-level `main.*` I/O wire(s) were "
                    "eliminated by linear substitution (witness_idx == -1), shifting R1CS input slots. "
                    "Recompile with `circom --r1cs --sym --O0` or pass the `.circom` file directly so "
                    "`unsat verify` can automatically recompile with `--O0`."
                ),
            },
        )

    static_res = run_static_propagation(ir)
    findings: list[Finding] = []
    f_idx = 0

    def _next_id() -> str:
        nonlocal f_idx
        f_idx += 1
        return f"UNSAT-{f_idx:03d}"

    if static_res.dangling_signal_ids:
        names = [ir.signal_name(sid) for sid in static_res.dangling_signal_ids]
        has_out = any(sid in set(ir.output_ids) for sid in static_res.dangling_signal_ids)
        findings.append(
            Finding(
                finding_id=_next_id(),
                rule_id="UNSAT-DANGLING-SIGNAL",
                severity=Severity.CRITICAL if has_out else Severity.HIGH,
                title="Unreferenced / Dangling Signal(s) Absent from All R1CS Constraints",
                description=(
                    f"Signals {names} never appear in any R1CS constraint, permitting arbitrary witness values."
                ),
                affected_signals=names,
                recommendation="Constrain every declared output and auxiliary signal using `<==` or `===`.",
                file_path=file_ref,
            )
        )

    if static_res.arrow_only_unconstrained_ids:
        names = [ir.signal_name(sid) for sid in static_res.arrow_only_unconstrained_ids]
        findings.append(
            Finding(
                finding_id=_next_id(),
                rule_id="UNSAT-ARROW-UNCONSTRAINED",
                severity=Severity.HIGH,
                title="Witness-Only `<--` Signal Not Statically Determined by Constraints",
                description=(
                    f"Signals {names} were assigned via `<--` (zero R1CS constraints) and are not uniquely pinned."
                ),
                affected_signals=names,
                recommendation="Replace `<--` with `<==` or add explicit `===` constraints.",
                file_path=file_ref,
            )
        )

    # Z3 Check 1: Output Determinism & Field Aliasing
    out_status = "unsat"
    out_ce: Counterexample | None = None
    if not static_res.statically_proven_output_deterministic:
        out_status, out_ce, _ = _run_twin_witness_query(
            ir, static_res, ir.output_ids, timeout_ms=timeout_ms
        )

    is_aliasing = False
    if out_status == "sat" and out_ce is not None and static_res.aliasing_suspects:
        suspect_names = {name for s in static_res.aliasing_suspects for name in s.bit_signal_names}
        if any(o in suspect_names for o in out_ce.differing_outputs):
            is_aliasing = True

    if out_status == "sat" and out_ce is not None:
        if is_aliasing:
            findings.append(
                Finding(
                    finding_id=_next_id(),
                    rule_id="UNSAT-FIELD-ALIASING",
                    severity=Severity.CRITICAL,
                    title="Field Aliasing Vulnerability in Bit-Decomposition (2^n >= p)",
                    description=(
                        f"Z3 synthesized two distinct valid binary witnesses for identical input "
                        f"{out_ce.shared_inputs}, differing on {len(out_ce.differing_outputs)} bit output(s) "
                        f"because 2^n >= p."
                    ),
                    affected_signals=out_ce.differing_outputs,
                    recommendation="Enforce strict canonical `< p` range via `Num2Bits_strict` / `AliasCheck`.",
                    file_path=file_ref,
                    counterexample=out_ce,
                )
            )
        else:
            findings.append(
                Finding(
                    finding_id=_next_id(),
                    rule_id="UNSAT-NONDETERMINISTIC-OUTPUT",
                    severity=Severity.CRITICAL,
                    title="Under-Constrained Circuit: Output Non-Determinism Proven by Z3",
                    description=(
                        f"Z3 synthesized two valid witnesses satisfying all {ir.num_constraints} R1CS "
                        f"constraints with identical inputs {out_ce.shared_inputs} yet distinct outputs "
                        f"{out_ce.differing_outputs}."
                    ),
                    affected_signals=out_ce.differing_outputs,
                    recommendation="Add missing R1CS constraints so inputs uniquely determine all outputs.",
                    file_path=file_ref,
                    counterexample=out_ce,
                )
            )

    # Z3 Check 2: Strong Witness Uniqueness (Internal Signal Malleability)
    int_status = "unsat"
    int_ce: Counterexample | None = None
    if check_strong_uniqueness and out_status == "unsat" and not static_res.statically_proven_strong_unique:
        post_out_static = run_static_propagation(ir, extra_known_ids=set(ir.output_ids))
        if post_out_static.unknown_intermediate_ids:
            int_status, int_ce, _ = _run_twin_witness_query(
                ir,
                post_out_static,
                post_out_static.unknown_intermediate_ids,
                timeout_ms=timeout_ms,
                extra_shared_ids=set(ir.output_ids),
            )
        if int_status == "sat" and int_ce is not None:
            findings.append(
                Finding(
                    finding_id=_next_id(),
                    rule_id="UNSAT-INTERNAL-MALLEABILITY",
                    severity=Severity.MEDIUM,
                    title="Outputs Are Deterministic, But Internal Witness Signal(s) Are Malleable",
                    description=(
                        f"Two distinct valid witnesses share identical inputs and outputs yet differ on "
                        f"internal signal(s) {int_ce.differing_internals}."
                    ),
                    affected_signals=int_ce.differing_internals,
                    recommendation="Add constraints pinning auxiliary witness signals if proof malleability matters.",
                    file_path=file_ref,
                    counterexample=int_ce,
                )
            )

    # Z3 Check 3: Semantic Comparator Domain Bounds
    cmp_results = []
    cmp_findings: list[Finding] = []
    if check_comparators:
        cmp_results, cmp_findings, _ = check_comparator_domain_bounds(
            ir,
            static_res,
            timeout_ms=timeout_ms,
            start_finding_index=f_idx + 1,
            file_path=file_ref,
        )
        findings.extend(cmp_findings)
        f_idx += len(cmp_findings)

    # Final Verification Status
    has_cmp_vuln = any(r.status == "sat" for r in cmp_results)
    has_cmp_unknown = any(r.status == "unknown" for r in cmp_results)

    if out_status == "sat":
        status = VerificationStatus.VULNERABLE_ALIASING if is_aliasing else VerificationStatus.VULNERABLE_NONDETERMINISTIC
    elif has_cmp_vuln:
        status = VerificationStatus.VULNERABLE_UNBOUNDED_COMPARATOR
    elif out_status == "unknown" or int_status == "unknown" or has_cmp_unknown:
        status = VerificationStatus.UNKNOWN_TIMEOUT
    elif int_status == "sat":
        status = VerificationStatus.WEAK_MALLEABLE_INTERNAL
    elif check_strong_uniqueness:
        status = VerificationStatus.PROVEN_STRONG_UNIQUE
    else:
        status = VerificationStatus.PROVEN_DETERMINISTIC

    elapsed = time.perf_counter() - t_total
    summary_dict: dict[str, Any] = {
        "critical_findings": sum(1 for f in findings if f.severity == Severity.CRITICAL),
        "high_findings": sum(1 for f in findings if f.severity == Severity.HIGH),
        "medium_findings": sum(1 for f in findings if f.severity == Severity.MEDIUM),
        "comparators_checked": len(cmp_results),
        "comparators_vulnerable": sum(1 for r in cmp_results if r.status == "sat"),
        "comparators_proven_safe": sum(1 for r in cmp_results if r.status == "unsat"),
        "statically_proven_unique": static_res.statically_proven_strong_unique,
        "boolean_signals_detected": len(static_res.boolean_signal_ids),
        "aliasing_suspects_detected": len(static_res.aliasing_suspects),
    }
    if ir.metadata.get("auto_fallback_from_opt"):
        summary_dict["auto_fallback_from_opt"] = ir.metadata["auto_fallback_from_opt"]
        summary_dict["circom_opt_level"] = ir.metadata.get("circom_opt_level", "--O0")

    return VerificationReport(
        target_name=ir.name,
        target_path=file_ref,
        field_prime=str(ir.field_prime),
        status=status,
        num_signals=ir.num_signals,
        num_constraints=ir.num_constraints,
        num_inputs=len(ir.input_ids),
        num_outputs=len(ir.output_ids),
        solve_time_sec=elapsed,
        findings=findings,
        summary=summary_dict,
    )

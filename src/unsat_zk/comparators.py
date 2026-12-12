"""Semantic R1CS-Z3 Comparator Domain-Overflow Prover.

Detects bit-bounded finite-field comparator sub-components (``LessThan(n)``,
``GreaterThan(n)``, ``LessEqThan(n)``, ``GreaterEqThan(n)``) purely from
R1CS constraints + ``.sym`` signal hierarchy, infers the exact unsigned
integer relation directly from R1CS linear equations (surviving ``circom --O1``
and ``--O2`` linear wire elimination), and queries Z3 over the full circuit R1CS
to check whether inputs outside ``[0, 2^n)`` permit semantic inversion.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
import time
from typing import Sequence

import z3

from unsat_zk.prover import (
    Counterexample,
    Finding,
    Severity,
    StaticPropagationResult,
    Z3FiniteFieldBackend,
    verify_r1cs_witness_mod_p,
)
from unsat_zk.r1cs import CircuitIR

_IN_SIG_RE = re.compile(r"^(?:(?P<prefix>.+)(?:\.|__))?in\[(?P<idx>[01])\]$")
_OUT_SIG_RE = re.compile(r"^(?:(?P<prefix>.+)(?:\.|__))?out$")
_BIT_SIG_RE = re.compile(
    r"^(?:(?P<prefix>.+?)(?:\.|__))?(?P<subcomp>[A-Za-z_]\w*)(?:\.|__)out\[(?P<idx>\d+)\]$"
)


@dataclass(frozen=True)
class DetectedComparator:
    """Inferred bit-bounded comparator component inside an R1CS circuit."""

    prefix: str
    bit_width: int
    in0_id: int
    in1_id: int
    out_id: int
    bit_ids: tuple[int, ...]
    relation: str  # "LT" | "GT" | "LE" | "GE"


@dataclass(frozen=True)
class ComparatorCheckResult:
    """Outcome of checking one comparator component in Z3."""

    comparator: DetectedComparator
    status: str  # "sat" | "unsat" | "unknown"
    solve_time_sec: float
    finding: Finding | None = None


def _all_wire_symbols(ir: CircuitIR) -> list[tuple[int, str]]:
    pairs: list[tuple[int, str]] = []
    seen: set[tuple[int, str]] = set()
    for s in ir.signals:
        if s.sig_id > 0:
            key = (s.sig_id, s.name)
            if key not in seen:
                seen.add(key)
                pairs.append(key)
    raw_aliases = ir.metadata.get("sym_aliases") or {}
    for wid_k, names in raw_aliases.items():
        wid = int(wid_k)
        if wid <= 0 or wid >= ir.num_signals:
            continue
        for name in names:
            key = (wid, str(name))
            if key not in seen:
                seen.add(key)
                pairs.append(key)
    return pairs


def _extract_linear_equations(ir: CircuitIR) -> list[dict[int, int]]:
    p = ir.field_prime
    eqs: list[dict[int, int]] = []
    for c in ir.constraints:
        a, b, r = c.a, c.b, c.c
        a_nonconst = [k for k, v in a.items() if k != 0 and v % p != 0]
        b_nonconst = [k for k, v in b.items() if k != 0 and v % p != 0]
        lin: dict[int, int] | None = None
        if not a_nonconst and not b_nonconst:
            lin = {0: (a.get(0, 0) * b.get(0, 0)) % p}
            for k, v in r.items():
                lin[k] = (lin.get(k, 0) - v) % p
        elif not a_nonconst:
            ca = a.get(0, 0) % p
            lin = {k: (ca * v) % p for k, v in b.items()}
            for k, v in r.items():
                lin[k] = (lin.get(k, 0) - v) % p
        elif not b_nonconst:
            cb = b.get(0, 0) % p
            lin = {k: (cb * v) % p for k, v in a.items()}
            for k, v in r.items():
                lin[k] = (lin.get(k, 0) - v) % p
        if lin is not None:
            cleaned = {k: v % p for k, v in lin.items() if v % p != 0}
            if cleaned:
                eqs.append(cleaned)
    return eqs


def _scale_eq(eq: dict[int, int], factor: int, prime: int) -> dict[int, int]:
    return {k: (v * factor) % prime for k, v in eq.items() if (v * factor) % prime != 0}


def _combine_eqs_eliminate(
    eq1: dict[int, int], eq2: dict[int, int], elim_id: int, prime: int
) -> dict[int, int]:
    c1 = eq1.get(elim_id, 0) % prime
    c2 = eq2.get(elim_id, 0) % prime
    if c1 == 0 or c2 == 0:
        return dict(eq1)
    factor = (c1 * pow(c2, prime - 2, prime)) % prime
    out = dict(eq1)
    for k, v in eq2.items():
        nv = (out.get(k, 0) - factor * v) % prime
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _infer_comparator_pure_r1cs(
    bit_ids: Sequence[int],
    lin_eqs: Sequence[dict[int, int]],
    prime: int,
    preferred_in0: int | None = None,
    preferred_in1: int | None = None,
    preferred_out: int | None = None,
) -> tuple[int, int, int, str] | None:
    """Infer ``(in0_id, in1_id, out_id, relation)`` directly from R1CS linear equations."""
    k = len(bit_ids)
    n = k - 1
    if n < 1 or k > 253:
        return None
    bit_set = set(bit_ids)
    msb_id = bit_ids[n]

    packing_eq: dict[int, int] | None = None
    for eq in lin_eqs:
        if not bit_set.issubset(eq.keys()):
            continue
        c0 = eq[bit_ids[0]] % prime
        if c0 == 0:
            continue
        norm = _scale_eq(eq, pow(c0, prime - 2, prime), prime)
        if all(norm.get(bit_ids[i], 0) == (1 << i) % prime for i in range(k)):
            packing_eq = norm
            break
    if packing_eq is None:
        return None

    combined = dict(packing_eq)
    used_eqs = {id(packing_eq)}
    for _ in range(2):
        rest_vars = [wid for wid in combined if wid != 0 and wid not in bit_set]
        if len(rest_vars) == 2 and (combined.get(0, 0) % prime) != 0:
            break
        if len(rest_vars) != 1:
            break
        mid_id = rest_vars[0]
        chosen_eq: dict[int, int] | None = None
        for eq in lin_eqs:
            if id(eq) in used_eqs or mid_id not in eq:
                continue
            other_vars = [w for w in eq if w != 0 and w != mid_id and w not in bit_set]
            if len(other_vars) >= 2 or (len(other_vars) >= 1 and eq.get(0, 0) % prime != 0):
                chosen_eq = eq
                break
        if chosen_eq is None:
            break
        used_eqs.add(id(chosen_eq))
        combined = _combine_eqs_eliminate(combined, chosen_eq, mid_id, prime)

    non_bit_vars = [wid for wid in combined if wid != 0 and wid not in bit_set]
    if len(non_bit_vars) != 2:
        return None

    rhs_const = (-combined.get(0, 0)) % prime
    pow2_n = (1 << n) % prime
    neg_one = prime - 1

    pos_wire: int | None = None
    neg_wire: int | None = None
    for wid in non_bit_vars:
        rhs_c = (-combined[wid]) % prime
        if rhs_c == 1:
            pos_wire = wid
        elif rhs_c == neg_one:
            neg_wire = wid
    if pos_wire is None or neg_wire is None:
        return None

    if rhs_const == pow2_n:
        base_is_strict = True
    elif rhs_const == (pow2_n - 1) % prime:
        base_is_strict = False
    else:
        return None

    if preferred_in0 is not None and preferred_in1 is not None and {preferred_in0, preferred_in1} == {pos_wire, neg_wire}:
        in0_id, in1_id = preferred_in0, preferred_in1
    else:
        in0_id, in1_id = pos_wire, neg_wire

    out_id: int | None = preferred_out
    out_inverted: bool | None = None

    def _check_out_eq(cand_out: int) -> bool | None:
        if cand_out == msb_id:
            return False
        for eq in lin_eqs:
            eq_vars = {wid for wid in eq if wid != 0}
            if eq_vars == {cand_out, msb_id}:
                norm = _scale_eq(eq, pow(eq[cand_out], prime - 2, prime), prime)
                c_msb = norm.get(msb_id, 0)
                c0 = norm.get(0, 0)
                if c_msb == 1 and c0 == neg_one:
                    return True
                if c_msb == neg_one and c0 == 0:
                    return False
        return None

    if out_id is not None:
        out_inverted = _check_out_eq(out_id)
    if out_inverted is None:
        for eq in lin_eqs:
            eq_vars = {wid for wid in eq if wid != 0}
            if msb_id in eq_vars and len(eq_vars) == 2:
                other = next(w for w in eq_vars if w != msb_id)
                inv_flag = _check_out_eq(other)
                if inv_flag is not None:
                    out_id = other
                    out_inverted = inv_flag
                    break
    if out_id is None or out_inverted is None:
        out_id = msb_id
        out_inverted = False

    if in0_id == pos_wire:
        rel = ("LT" if out_inverted else "GE") if base_is_strict else ("LE" if out_inverted else "GT")
    else:
        rel = ("GT" if out_inverted else "LE") if base_is_strict else ("GE" if out_inverted else "LT")
    return in0_id, in1_id, out_id, rel


def detect_comparator_components(
    ir: CircuitIR,
    static_res: StaticPropagationResult,
) -> list[DetectedComparator]:
    pairs = _all_wire_symbols(ir)
    in_map: dict[str, dict[int, int]] = {}
    out_map: dict[str, int] = {}
    bits_map: dict[str, dict[str, dict[int, int]]] = {}

    for wid, sname in pairs:
        m_in = _IN_SIG_RE.match(sname)
        if m_in:
            in_map.setdefault(m_in.group("prefix") or "", {})[int(m_in.group("idx"))] = wid
        m_out = _OUT_SIG_RE.match(sname)
        if m_out:
            out_map[m_out.group("prefix") or ""] = wid
        m_bit = _BIT_SIG_RE.match(sname)
        if m_bit:
            bits_map.setdefault(m_bit.group("prefix") or "", {}).setdefault(m_bit.group("subcomp"), {})[
                int(m_bit.group("idx"))
            ] = wid

    if not bits_map:
        return []

    lin_eqs = _extract_linear_equations(ir)
    detected: list[DetectedComparator] = []
    seen_keys: set[tuple[int, int, int, tuple[int, ...]]] = set()

    for pref, subcomps in bits_map.items():
        ins = in_map.get(pref) or {}
        for _subc, bdict in subcomps.items():
            k = len(bdict)
            if k < 2 or k > 253 or any(i not in bdict for i in range(k)):
                continue
            bit_ids = tuple(bdict[i] for i in range(k))
            if not all(bid in static_res.boolean_signal_ids for bid in bit_ids):
                continue
            inferred = _infer_comparator_pure_r1cs(
                bit_ids,
                lin_eqs,
                ir.field_prime,
                preferred_in0=ins.get(0),
                preferred_in1=ins.get(1),
                preferred_out=out_map.get(pref),
            )
            if inferred is None:
                continue
            in0_id, in1_id, out_id, relation = inferred
            key = (in0_id, in1_id, out_id, bit_ids)
            if key in seen_keys:
                continue
            seen_keys.add(key)
            detected.append(
                DetectedComparator(
                    prefix=pref or ir.name,
                    bit_width=k - 1,
                    in0_id=in0_id,
                    in1_id=in1_id,
                    out_id=out_id,
                    bit_ids=bit_ids,
                    relation=relation,
                )
            )
    return detected


def _inverted_relation_z3(rel: str, in0: z3.ArithRef, in1: z3.ArithRef) -> z3.BoolRef:
    if rel == "LT":
        return in0 >= in1
    if rel == "GT":
        return in0 <= in1
    if rel == "LE":
        return in0 > in1
    if rel == "GE":
        return in0 < in1
    raise ValueError(f"Unknown comparator relation: {rel!r}")


def _inverted_relation_holds_py(rel: str, in0: int, in1: int) -> bool:
    if rel == "LT":
        return in0 >= in1
    if rel == "GT":
        return in0 <= in1
    if rel == "LE":
        return in0 > in1
    if rel == "GE":
        return in0 < in1
    return False


def _relation_symbol(rel: str) -> str:
    return {"LT": "<", "GT": ">", "LE": "<=", "GE": ">="}.get(rel, rel)


def _derive_sound_bitpack_upper_bounds(
    ir: CircuitIR,
    static_res: StaticPropagationResult,
) -> dict[int, int]:
    """Derive 100% sound upper bounds ``w[x] < 2^k`` from R1CS bit-packing constraints."""
    p = ir.field_prime
    bool_ids = set(static_res.boolean_signal_ids)
    bounds: dict[int, int] = {}
    for eq in _extract_linear_equations(ir):
        if 0 in eq:
            continue
        non_bools = [wid for wid in eq if wid not in bool_ids]
        if len(non_bools) != 1:
            continue
        x_id = non_bools[0]
        c_x = eq[x_id] % p
        if c_x == 0:
            continue
        scale = ((-1) * pow(c_x, p - 2, p)) % p
        norm = _scale_eq(eq, scale, p)
        bit_coeffs = sorted((coeff, wid) for wid, coeff in norm.items() if wid != x_id)
        k = len(bit_coeffs)
        if k < 1 or (1 << k) >= p:
            continue
        if all(bit_coeffs[i][0] == (1 << i) for i in range(k)):
            upper = 1 << k
            if x_id not in bounds or upper < bounds[x_id]:
                bounds[x_id] = upper
    return bounds


def _check_single_comparator(
    ir: CircuitIR,
    static_res: StaticPropagationResult,
    comp: DetectedComparator,
    timeout_ms: int,
    finding_id: str,
    file_path: str,
) -> ComparatorCheckResult:
    t0 = time.perf_counter()
    p = ir.field_prime
    sig_names = [s.name for s in ir.signals]
    c_tuples = ir.constraint_tuples()
    bitpack_bounds = _derive_sound_bitpack_upper_bounds(ir, static_res)

    # Sound Linear-Relaxation Fast-Path (QF_LIA over-approximation)
    rel_backend = Z3FiniteFieldBackend(
        prime=p,
        timeout_ms=min(3000, timeout_ms),
        boolean_signal_ids=set(static_res.boolean_signal_ids),
    )
    rel_solver = rel_backend.create_solver(timeout_ms=min(3000, timeout_ms))
    rw = rel_backend.allocate_witness(rel_solver, ir.num_signals, sig_names, tag="crel")
    for idx, (a, b, c) in enumerate(c_tuples):
        a_nc = [k for k, v in a.items() if k != 0 and v % p != 0]
        b_nc = [k for k, v in b.items() if k != 0 and v % p != 0]
        if not a_nc or not b_nc:
            rel_backend.add_r1cs_constraint(rel_solver, a, b, c, rw.vars, tag=f"crel_c{idx}")
    for wid, upper in bitpack_bounds.items():
        rel_solver.add(rw.vars[wid] < upper)
    rel_solver.add(rw.vars[comp.out_id] == 1)
    rel_solver.add(_inverted_relation_z3(comp.relation, rw.vars[comp.in0_id], rw.vars[comp.in1_id]))
    if rel_solver.check() == z3.unsat:
        return ComparatorCheckResult(
            comparator=comp,
            status="unsat",
            solve_time_sec=time.perf_counter() - t0,
            finding=None,
        )

    backend = Z3FiniteFieldBackend(
        prime=p,
        timeout_ms=timeout_ms,
        boolean_signal_ids=set(static_res.boolean_signal_ids),
    )
    solver = backend.create_solver(timeout_ms=timeout_ms)
    w = backend.allocate_witness(solver, ir.num_signals, sig_names, tag="cmp")
    for idx, (a, b, c) in enumerate(c_tuples):
        backend.add_r1cs_constraint(solver, a, b, c, w.vars, tag=f"cmp_c{idx}")
    for wid, upper in bitpack_bounds.items():
        solver.add(w.vars[wid] < upper)

    solver.add(w.vars[comp.out_id] == 1)
    solver.add(_inverted_relation_z3(comp.relation, w.vars[comp.in0_id], w.vars[comp.in1_id]))

    res = solver.check()
    elapsed = time.perf_counter() - t0

    if res == z3.sat:
        m = solver.model()
        w_vals: list[int] = [1]
        for sid in range(1, ir.num_signals):
            ev = m.eval(w.vars[sid], model_completion=True)
            w_vals.append(int(ev.as_long()) % p)

        ok_r1cs, _ = verify_r1cs_witness_mod_p(c_tuples, w_vals, p)
        in0_v = w_vals[comp.in0_id]
        in1_v = w_vals[comp.in1_id]
        out_v = w_vals[comp.out_id]
        verified = bool(ok_r1cs and out_v == 1 and _inverted_relation_holds_py(comp.relation, in0_v, in1_v))

        in0_name = ir.signal_name(comp.in0_id)
        in1_name = ir.signal_name(comp.in1_id)
        out_name = ir.signal_name(comp.out_id)
        rel_sym = _relation_symbol(comp.relation)

        ce = Counterexample(
            field_prime=str(p),
            shared_inputs={ir.signal_name(sid): str(w_vals[sid]) for sid in ir.input_ids},
            witness_1={s.name: str(w_vals[s.sig_id]) for s in ir.signals if s.sig_id != 0},
            witness_2={},
            differing_outputs=[out_name],
            differing_internals=[],
            independently_verified_mod_p=verified,
        )

        finding = Finding(
            finding_id=finding_id,
            rule_id="UNSAT-UNBOUNDED-COMPARATOR",
            severity=Severity.CRITICAL,
            title=(
                f"Unbounded {comp.bit_width}-Bit Comparator ({comp.prefix}): "
                f"Field Wrap-Around Inverts `{in0_name} {rel_sym} {in1_name}`"
            ),
            description=(
                f"Z3 synthesized a valid witness satisfying all {ir.num_constraints} R1CS constraints "
                f"where comparator `{comp.prefix}` (n={comp.bit_width}) outputs `{out_name} = 1`, "
                f"yet over [0, p) `{in0_name} = {in0_v}` and `{in1_name} = {in1_v}` violate `{rel_sym}`."
            ),
            affected_signals=[in0_name, in1_name, out_name],
            recommendation=(
                f"Enforce `Num2Bits({comp.bit_width})` range checks on both `{in0_name}` and `{in1_name}` "
                f"before passing them into `{comp.prefix}`."
            ),
            file_path=file_path,
            counterexample=ce,
            metadata={
                "comparator_prefix": comp.prefix,
                "bit_width": comp.bit_width,
                "relation": comp.relation,
                "in0_signal": in0_name,
                "in1_signal": in1_name,
                "out_signal": out_name,
                "in0_value": str(in0_v),
                "in1_value": str(in1_v),
                "out_value": str(out_v),
                "independently_verified_mod_p": verified,
                "solve_time_sec": round(elapsed, 4),
            },
        )
        return ComparatorCheckResult(comparator=comp, status="sat", solve_time_sec=elapsed, finding=finding)

    return ComparatorCheckResult(comparator=comp, status=str(res), solve_time_sec=elapsed, finding=None)


def check_comparator_domain_bounds(
    ir: CircuitIR,
    static_res: StaticPropagationResult,
    *,
    timeout_ms: int = 30_000,
    start_finding_index: int = 1,
    file_path: str = "",
) -> tuple[list[ComparatorCheckResult], list[Finding], float]:
    """Detect and formally verify domain bounds of all comparators in ``ir``."""
    t0 = time.perf_counter()
    comps = detect_comparator_components(ir, static_res)
    results: list[ComparatorCheckResult] = []
    findings: list[Finding] = []
    idx = start_finding_index
    for comp in comps:
        fid = f"UNSAT-CMP-{idx:03d}"
        res = _check_single_comparator(
            ir,
            static_res,
            comp,
            timeout_ms=timeout_ms,
            finding_id=fid,
            file_path=file_path or ir.name,
        )
        results.append(res)
        if res.finding is not None:
            findings.append(res.finding)
            idx += 1
    return results, findings, time.perf_counter() - t0

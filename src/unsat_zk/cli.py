"""Command-line interface for ``unsat-zk`` (``unsat`` entrypoint).

Subcommands:
  - ``unsat verify <target>``: Formally verify a ``.r1cs``, snarkjs ``.json``,
    or ``.circom`` circuit in Z3 over ``F_p`` (text / JSON / SARIF 2.1.0).
  - ``unsat scan <path>``: Run fast static Circom risk pre-scan on a file or repo.
  - ``unsat benchmark``: Run reproducible built-in formal verification benchmarks
    across canonical ZK bug classes and their formally sound patches.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import tempfile
from typing import Any

from unsat_zk import __version__
from unsat_zk.prover import VerificationReport, VerificationStatus, verify_circuit
from unsat_zk.r1cs import (
    BN254_SCALAR_FIELD,
    CircuitBuilder,
    CircuitIR,
    load_circuit,
    load_r1cs_binary,
    write_r1cs_binary,
)
from unsat_zk.sarif import (
    format_scan_text,
    format_table,
    format_verification_text,
    scan_report_to_sarif,
    verification_report_to_sarif,
)
from unsat_zk.scanner import scan_path


# ---------------------------------------------------------------------------
# Built-In Reproducible Formal Verification Benchmarks
# ---------------------------------------------------------------------------
def build_num2bits_circuit(num_bits: int, *, field_prime: int = BN254_SCALAR_FIELD) -> CircuitIR:
    """Construct exact R1CS for ``Num2Bits(num_bits)`` over ``F_p``."""
    b = CircuitBuilder(f"Num2Bits_{num_bits}", field_prime=field_prime)
    inp = b.add_input("in")
    bits: list[int] = []
    lc: dict[int, int] = {}
    for i in range(num_bits):
        bid = b.add_output(f"out[{i}]")
        bits.append(bid)
        b.add_boolean(bid)
        lc[bid] = (1 << i) % field_prime
    b.add_linear_eq(lc, {inp: 1}, source=f"sum(2^i * out[i]) === in (n={num_bits})")
    return b.build()


def build_lessthan_circuit(
    bit_width: int,
    *,
    guarded: bool,
    simulate_o1: bool = False,
    field_prime: int = BN254_SCALAR_FIELD,
) -> CircuitIR:
    """Construct exact R1CS for ``LessThan(bit_width)`` (unguarded or ``Num2Bits``-guarded)."""
    tag = "Guarded" if guarded else "Unguarded"
    opt_tag = "_O1" if simulate_o1 else ""
    b = CircuitBuilder(f"{tag}LessThan_{bit_width}{opt_tag}", field_prime=field_prime)
    in0 = b.add_input("a")
    in1 = b.add_input("b")
    out = b.add_output("out")

    if guarded:
        for label, inp_id in (("rc_a", in0), ("rc_b", in1)):
            lc_rc: dict[int, int] = {}
            for i in range(bit_width):
                bid = b.add_intermediate(f"{label}.out[{i}]")
                b.add_boolean(bid)
                lc_rc[bid] = (1 << i) % field_prime
            b.add_linear_eq(lc_rc, {inp_id: 1}, source=f"Num2Bits({bit_width}) guard on {label}")

    # Core LessThan(n): Num2Bits(n+1) on (a + 2^n - b); out === 1 - n2b.out[n]
    lc_cmp: dict[int, int] = {}
    cmp_bits: list[int] = []
    for i in range(bit_width + 1):
        bid = b.add_intermediate(f"lt.n2b.out[{i}]")
        cmp_bits.append(bid)
        b.add_boolean(bid)
        lc_cmp[bid] = (1 << i) % field_prime

    pow2_n = (1 << bit_width) % field_prime
    if simulate_o1:
        # Simulate `circom --O1` eliminating `lt.in[0]`, `lt.in[1]`, `lt.n2b.in` intermediate wires!
        b.add_linear_eq(
            lc_cmp,
            {in0: 1, in1: (-1) % field_prime, 0: pow2_n},
            source="O1-inlined comparator bit-packing",
        )
    else:
        lt_in0 = b.add_intermediate("lt.in[0]")
        lt_in1 = b.add_intermediate("lt.in[1]")
        n2b_in = b.add_intermediate("lt.n2b.in")
        b.add_linear_eq({lt_in0: 1}, {in0: 1})
        b.add_linear_eq({lt_in1: 1}, {in1: 1})
        b.add_linear_eq({n2b_in: 1}, {lt_in0: 1, lt_in1: (-1) % field_prime, 0: pow2_n})
        b.add_linear_eq(lc_cmp, {n2b_in: 1})

    b.add_linear_eq({out: 1}, {0: 1, cmp_bits[bit_width]: (-1) % field_prime}, source="out === 1 - msb")
    ir = b.build()
    if not simulate_o1:
        ir.metadata["sym_aliases"] = {
            out: ["main.out", "main.lt.out"],
        }
    return ir


def build_quadratic_circuit(*, underconstrained: bool, field_prime: int = BN254_SCALAR_FIELD) -> CircuitIR:
    """Construct an under-constrained vs. properly constrained quadratic witness circuit."""
    b = CircuitBuilder(
        "UnderConstrainedSquare" if underconstrained else "ConstrainedSquare",
        field_prime=field_prime,
    )
    x = b.add_input("x")
    y = b.add_input("y")
    out = b.add_output("out")
    if underconstrained:
        # Missing quadratic constraint: `out` is only linked to `x * y` via unconstrained witness
        tmp = b.add_intermediate("tmp")
        b.add_constraint({x: 1}, {y: 1}, {tmp: 1}, source="tmp <== x * y")
        b.mark_arrow_assignment(out)
        # Weak constraint `out * 0 === 0` leaves `out` completely free
        b.add_constraint({out: 1}, {}, {}, source="weak zero constraint")
    else:
        b.add_constraint({x: 1}, {y: 1}, {out: 1}, source="out <== x * y")
    return b.build()


def run_benchmarks(*, timeout_ms: int = 30_000) -> list[dict[str, Any]]:
    """Run all 6 canonical formal verification benchmarks via binary ``.r1cs`` + ``.sym`` round-trip."""
    cases: list[tuple[str, CircuitIR, str]] = [
        ("BN254 Num2Bits(254) Aliasing", build_num2bits_circuit(254), "VULNERABLE_ALIASING"),
        ("BN254 Num2Bits(253) Sound", build_num2bits_circuit(253), "PROVEN_STRONG_UNIQUE"),
        ("Unguarded LessThan(32) Wrap-Around", build_lessthan_circuit(32, guarded=False), "VULNERABLE_UNBOUNDED_COMPARATOR"),
        ("Guarded LessThan(32) (--O1) Sound", build_lessthan_circuit(32, guarded=True, simulate_o1=True), "PROVEN_STRONG_UNIQUE"),
        ("Under-Constrained Quadratic Output", build_quadratic_circuit(underconstrained=True), "VULNERABLE_NONDETERMINISTIC"),
        ("Constrained Quadratic Product", build_quadratic_circuit(underconstrained=False), "PROVEN_STRONG_UNIQUE"),
    ]

    results: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="unsat_bench_") as tmpdir:
        for label, ir, expected_status in cases:
            r1cs_p = Path(tmpdir) / f"{ir.name}.r1cs"
            sym_p = Path(tmpdir) / f"{ir.name}.sym"
            write_r1cs_binary(ir, r1cs_p, sym_path=sym_p)
            loaded_ir = load_r1cs_binary(r1cs_p, sym_path=sym_p, name=ir.name)
            rep: VerificationReport = verify_circuit(
                loaded_ir,
                target_path=r1cs_p.name,
                check_strong_uniqueness=True,
                check_comparators=True,
                timeout_ms=timeout_ms,
            )
            verified_ce = any(
                f.counterexample is not None and f.counterexample.independently_verified_mod_p
                for f in rep.findings
            )
            results.append({
                "benchmark": label,
                "constraints": rep.num_constraints,
                "signals": rep.num_signals,
                "expected": expected_status,
                "actual": rep.status.value,
                "passed": rep.status.value == expected_status,
                "mod_p_counterexample_verified": verified_ce,
                "solve_time_sec": round(rep.solve_time_sec, 4),
            })
    return results


# ---------------------------------------------------------------------------
# Subcommand Handlers
# ---------------------------------------------------------------------------
def _write_or_print(content: str, out_path: str | None) -> None:
    if out_path:
        p = Path(out_path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
    else:
        print(content)


def _cmd_verify(args: argparse.Namespace) -> int:
    try:
        ir = load_circuit(
            args.target,
            sym_path=args.sym,
            include_dirs=args.include or (),
            opt_level=args.opt,
            template_args=args.template_args or (),
        )
    except Exception as exc:
        print(f"Error loading circuit `{args.target}`: {exc}", file=sys.stderr)
        return 2

    report = verify_circuit(
        ir,
        target_path=str(args.target),
        check_strong_uniqueness=not bool(args.output_only),
        check_comparators=not bool(args.no_comparators),
        timeout_ms=max(500, int(float(args.timeout) * 1000)),
    )

    if args.format == "json":
        output = report.to_json(indent=2)
    elif args.format == "sarif":
        output = verification_report_to_sarif(report)
    else:
        output = format_verification_text(report)

    _write_or_print(output, args.out)
    if args.strict_timeout and report.status == VerificationStatus.UNKNOWN_TIMEOUT:
        return 1
    if args.fail_on_findings and (report.is_vulnerable or len(report.findings) > 0):
        return 1
    return 0


def _cmd_scan(args: argparse.Namespace) -> int:
    try:
        report = scan_path(args.path, include_tests=bool(args.include_tests))
    except Exception as exc:
        print(f"Error scanning `{args.path}`: {exc}", file=sys.stderr)
        return 2

    if args.format == "json":
        output = json.dumps(report.to_dict(), indent=2)
    elif args.format == "sarif":
        output = scan_report_to_sarif(report)
    else:
        output = format_scan_text(report)

    _write_or_print(output, args.out)
    if args.fail_on_findings and len(report.findings) > 0:
        return 1
    return 0


def _cmd_benchmark(args: argparse.Namespace) -> int:
    rows = run_benchmarks(timeout_ms=max(1000, int(float(args.timeout) * 1000)))
    all_ok = all(r["passed"] for r in rows)

    if args.format == "json":
        payload = {
            "tool": "unsat-zk",
            "version": __version__,
            "all_passed": all_ok,
            "benchmarks": rows,
        }
        _write_or_print(json.dumps(payload, indent=2), args.out)
    else:
        table_rows = [
            [
                r["benchmark"],
                str(r["constraints"]),
                r["actual"],
                "SAT (verified mod p)" if r["mod_p_counterexample_verified"] else "UNSAT (proven)",
                f"{r['solve_time_sec']:.4f}s",
                "PASS" if r["passed"] else "FAIL",
            ]
            for r in rows
        ]
        header = f"=== UNSAT v{__version__} · REPRODUCIBLE R1CS-Z3 BENCHMARK SUITE ===\n"
        table = format_table(
            ["Benchmark", "Constraints", "Verdict", "Z3 Proof / Witness", "Time", "Check"],
            table_rows,
        )
        summary = f"\nPassed: {sum(1 for r in rows if r['passed'])}/{len(rows)}"
        _write_or_print(header + "\n" + table + summary, args.out)

    return 0 if all_ok else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="unsat",
        description="Unsat: Z3 formal verification engine for Circom and R1CS zero-knowledge circuits.",
    )
    parser.add_argument("--version", action="version", version=f"unsat-zk {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)

    p_ver = sub.add_parser("verify", help="Formally verify a .r1cs, snarkjs .json, or .circom circuit in Z3")
    p_ver.add_argument("target", help="Path to .r1cs binary, snarkjs .json, or .circom source file")
    p_ver.add_argument("--sym", default=None, help="Optional path to Circom .sym file (auto-detected if sibling)")
    p_ver.add_argument("-l", "--include", action="append", default=[], help="Circom library include directory")
    p_ver.add_argument("--opt", default="O1", choices=["O0", "O1", "O2"], help="Circom optimization flag (default: O1)")
    p_ver.add_argument("--template-args", nargs="*", type=int, default=[], help="Template args for subset parser")
    p_ver.add_argument("--format", default="text", choices=["text", "json", "sarif"], help="Output format")
    p_ver.add_argument("--out", default=None, help="Write output to file path instead of stdout")
    p_ver.add_argument("--timeout", type=float, default=30.0, help="Per-query Z3 timeout in seconds (default: 30)")
    p_ver.add_argument("--output-only", action="store_true", help="Skip internal witness malleability check")
    p_ver.add_argument("--no-comparators", action="store_true", help="Skip semantic comparator domain checks")
    p_ver.add_argument(
        "--fail-on-findings",
        action="store_true",
        help="Return exit code 1 if any vulnerability or finding is reported",
    )
    p_ver.add_argument(
        "--strict-timeout",
        action="store_true",
        help="Return exit code 1 if Z3 terminates with UNKNOWN_TIMEOUT (default: exit 0 cleanly)",
    )
    p_ver.set_defaults(func=_cmd_verify)

    p_scan = sub.add_parser("scan", help="Fast static Circom risk pre-scanner on a file or directory")
    p_scan.add_argument("path", help="Path to a .circom file or repository directory")
    p_scan.add_argument("--format", default="text", choices=["text", "json", "sarif"], help="Output format")
    p_scan.add_argument("--out", default=None, help="Write output to file path instead of stdout")
    p_scan.add_argument("--include-tests", action="store_true", help="Include test/ and mock/ directories")
    p_scan.add_argument(
        "--fail-on-findings",
        action="store_true",
        help="Return exit code 1 if any static risk finding is reported",
    )
    p_scan.set_defaults(func=_cmd_scan)

    p_bench = sub.add_parser("benchmark", help="Run built-in reproducible R1CS-Z3 verification benchmarks")
    p_bench.add_argument("--format", default="text", choices=["text", "json"], help="Output format")
    p_bench.add_argument("--out", default=None, help="Write output to file path instead of stdout")
    p_bench.add_argument("--timeout", type=float, default=30.0, help="Per-query Z3 timeout in seconds (default: 30)")
    p_bench.set_defaults(func=_cmd_benchmark)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())

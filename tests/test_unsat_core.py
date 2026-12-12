"""Core Formal Verification, Binary R1CS, SARIF 2.1.0 & Live Circom Tests for ``unsat-zk``."""

from __future__ import annotations

import json
from pathlib import Path
import pytest

from unsat_zk.cli import main as cli_main, run_benchmarks
from unsat_zk.prover import VerificationStatus, verify_circuit
from unsat_zk.r1cs import (
    BN254_SCALAR_FIELD,
    compile_circom_to_ir,
    load_r1cs_binary,
    resolve_circom_binary,
    write_r1cs_binary,
)
from unsat_zk.sarif import SARIF_SCHEMA_URL, verification_report_to_sarif
from unsat_zk.scanner import scan_circom_source

FIXTURES_DIR = Path(__file__).resolve().parent / "fixtures"


# ---------------------------------------------------------------------------
# 1. Pure-Python Binary `.r1cs` + `.sym` Formal Verification (Runs Everywhere)
# ---------------------------------------------------------------------------
def test_num2bits_254_aliasing_sat_vs_253_safe_unsat() -> None:
    ir_vuln = load_r1cs_binary(FIXTURES_DIR / "num2bits_254_aliasing.r1cs")
    assert ir_vuln.field_prime == BN254_SCALAR_FIELD
    assert ir_vuln.num_constraints == 255
    assert ir_vuln.metadata["sym_names_resolved"] is True

    rep_vuln = verify_circuit(ir_vuln, target_path="num2bits_254_aliasing.r1cs")
    assert rep_vuln.status == VerificationStatus.VULNERABLE_ALIASING
    assert rep_vuln.is_vulnerable is True
    assert any(
        f.rule_id == "UNSAT-FIELD-ALIASING"
        and f.counterexample is not None
        and f.counterexample.independently_verified_mod_p is True
        for f in rep_vuln.findings
    )

    ir_safe = load_r1cs_binary(FIXTURES_DIR / "num2bits_253_safe.r1cs")
    rep_safe = verify_circuit(ir_safe, target_path="num2bits_253_safe.r1cs")
    assert rep_safe.status == VerificationStatus.PROVEN_STRONG_UNIQUE
    assert rep_safe.is_vulnerable is False
    assert rep_safe.findings == []


def test_lessthan32_unguarded_wraparound_vs_guarded_o1_safe() -> None:
    ir_vuln = load_r1cs_binary(FIXTURES_DIR / "unguarded_lessthan32.r1cs")
    rep_vuln = verify_circuit(ir_vuln, target_path="unguarded_lessthan32.r1cs")
    assert rep_vuln.status == VerificationStatus.VULNERABLE_UNBOUNDED_COMPARATOR
    assert rep_vuln.summary["comparators_vulnerable"] == 1
    assert any(
        f.rule_id == "UNSAT-UNBOUNDED-COMPARATOR"
        and f.counterexample is not None
        and f.counterexample.independently_verified_mod_p is True
        for f in rep_vuln.findings
    )

    # Guarded LessThan(32) compiled with real `circom --O1` MUST be proven UNSAT (0 FPs)
    ir_safe = load_r1cs_binary(FIXTURES_DIR / "guarded_lessthan32_O1.r1cs")
    rep_safe = verify_circuit(ir_safe, target_path="guarded_lessthan32_O1.r1cs")
    assert rep_safe.status == VerificationStatus.PROVEN_STRONG_UNIQUE
    assert rep_safe.summary["comparators_checked"] == 1
    assert rep_safe.summary["comparators_proven_safe"] == 1
    assert rep_safe.summary["comparators_vulnerable"] == 0
    assert rep_safe.findings == []


def test_underconstrained_mul_vs_constrained_mul() -> None:
    ir_vuln = load_r1cs_binary(FIXTURES_DIR / "underconstrained_mul.r1cs")
    rep_vuln = verify_circuit(ir_vuln, target_path="underconstrained_mul.r1cs")
    assert rep_vuln.status == VerificationStatus.VULNERABLE_NONDETERMINISTIC
    assert any(
        f.rule_id == "UNSAT-NONDETERMINISTIC-OUTPUT"
        and f.counterexample is not None
        and f.counterexample.independently_verified_mod_p is True
        for f in rep_vuln.findings
    )

    ir_safe = load_r1cs_binary(FIXTURES_DIR / "constrained_mul.r1cs")
    rep_safe = verify_circuit(ir_safe, target_path="constrained_mul.r1cs")
    assert rep_safe.status == VerificationStatus.PROVEN_STRONG_UNIQUE
    assert rep_safe.findings == []


def test_r1cs_binary_roundtrip_serialization(tmp_path: Path) -> None:
    orig = load_r1cs_binary(FIXTURES_DIR / "unguarded_lessthan32.r1cs")
    out_r1cs = tmp_path / "roundtrip.r1cs"
    out_sym = tmp_path / "roundtrip.sym"
    write_r1cs_binary(orig, out_r1cs, sym_path=out_sym)

    reloaded = load_r1cs_binary(out_r1cs, sym_path=out_sym)
    assert reloaded.field_prime == orig.field_prime
    assert reloaded.num_constraints == orig.num_constraints
    assert reloaded.num_signals == orig.num_signals
    rep = verify_circuit(reloaded)
    assert rep.status == VerificationStatus.VULNERABLE_UNBOUNDED_COMPARATOR


# ---------------------------------------------------------------------------
# 2. SARIF 2.1.0 Schema Validation, Static Scanner & CLI Exit Codes
# ---------------------------------------------------------------------------
def test_sarif_210_output_and_cli_exit_codes(tmp_path: Path) -> None:
    sarif_out = tmp_path / "aliasing.sarif.json"
    rc_vuln = cli_main([
        "verify",
        str(FIXTURES_DIR / "num2bits_254_aliasing.r1cs"),
        "--format",
        "sarif",
        "--out",
        str(sarif_out),
        "--fail-on-findings",
    ])
    assert rc_vuln == 1
    sarif = json.loads(sarif_out.read_text(encoding="utf-8"))
    assert sarif["$schema"] == SARIF_SCHEMA_URL
    assert sarif["version"] == "2.1.0"
    assert len(sarif["runs"]) == 1
    run = sarif["runs"][0]
    assert run["tool"]["driver"]["name"] == "Unsat"
    assert run["tool"]["driver"]["informationUri"] == "https://github.com/unsat-labs/unsat-zk"
    assert len(run["tool"]["driver"]["rules"]) >= 1
    assert len(run["results"]) >= 1
    res0 = run["results"][0]
    assert res0["ruleId"] == "UNSAT-FIELD-ALIASING"
    assert res0["level"] == "error"
    assert res0["locations"][0]["physicalLocation"]["region"]["startLine"] >= 1
    assert res0["properties"]["independentlyVerifiedModP"] is True

    # Safe circuit MUST return exit code 0 even with --fail-on-findings
    safe_json = tmp_path / "safe.json"
    rc_safe = cli_main([
        "verify",
        str(FIXTURES_DIR / "guarded_lessthan32_O1.r1cs"),
        "--format",
        "json",
        "--out",
        str(safe_json),
        "--fail-on-findings",
    ])
    assert rc_safe == 0
    safe_data = json.loads(safe_json.read_text(encoding="utf-8"))
    assert safe_data["status"] == "PROVEN_STRONG_UNIQUE"
    assert safe_data["is_vulnerable"] is False

    # Direct SARIF helper check on clean report (0 results, valid SARIF 2.1.0)
    ir_clean = load_r1cs_binary(FIXTURES_DIR / "constrained_mul.r1cs")
    clean_sarif = json.loads(verification_report_to_sarif(verify_circuit(ir_clean)))
    assert clean_sarif["version"] == "2.1.0"
    assert clean_sarif["runs"][0]["results"] == []


def test_circom_static_scanner_and_cli_scan(tmp_path: Path) -> None:
    sample_vuln = """
    pragma circom 2.1.6;
    template RiskySample() {
        signal input a;
        signal input b;
        signal output y;
        y <-- a + b;
        assert(a < 100);
        component n2b = Num2Bits(254);
        n2b.in <== a;
        component lt = LessThan(32);
        lt.in[0] <== a;
        lt.in[1] <== b;
    }
    """
    t_cnt, findings = scan_circom_source(sample_vuln, file_path="risky.circom")
    assert t_cnt == 1
    rule_ids = {f.rule_id for f in findings}
    assert "UNSAT-SCAN-ARROW-WITHOUT-CONSTRAINT" in rule_ids
    assert "UNSAT-SCAN-FIELD-ALIASING-RISK" in rule_ids
    assert "UNSAT-SCAN-ASSERT-NOT-CONSTRAINT" in rule_ids

    sarif_scan = tmp_path / "scan.sarif"
    rc = cli_main([
        "scan",
        str(FIXTURES_DIR),
        "--format",
        "sarif",
        "--out",
        str(sarif_scan),
        "--fail-on-findings",
    ])
    assert rc == 1
    scan_doc = json.loads(sarif_scan.read_text(encoding="utf-8"))
    assert scan_doc["version"] == "2.1.0"
    assert len(scan_doc["runs"][0]["results"]) >= 1


def test_builtin_benchmark_suite_passes() -> None:
    rows = run_benchmarks(timeout_ms=20_000)
    assert len(rows) == 6
    assert all(r["passed"] is True for r in rows)
    assert cli_main(["benchmark"]) == 0


# ---------------------------------------------------------------------------
# 3. Live `circom` Compilation Tests (Auto-Detected; Gracefully Skipped in Pure-Python CI)
# ---------------------------------------------------------------------------
@pytest.mark.skipif(
    resolve_circom_binary() is None,
    reason="circom compiler not installed in PATH / UNSAT_CIRCOM_BIN",
)
def test_live_circom_compilation_and_verification_end_to_end() -> None:
    ir_alias = compile_circom_to_ir(FIXTURES_DIR / "num2bits_254_aliasing.circom", opt_level="O1")
    rep_alias = verify_circuit(ir_alias)
    assert rep_alias.status == VerificationStatus.VULNERABLE_ALIASING

    ir_unguarded = compile_circom_to_ir(FIXTURES_DIR / "unguarded_lessthan32.circom", opt_level="O1")
    rep_unguarded = verify_circuit(ir_unguarded)
    assert rep_unguarded.status == VerificationStatus.VULNERABLE_UNBOUNDED_COMPARATOR

    ir_guarded = compile_circom_to_ir(FIXTURES_DIR / "guarded_lessthan32_O1.circom", opt_level="O1")
    rep_guarded = verify_circuit(ir_guarded)
    assert rep_guarded.status == VerificationStatus.PROVEN_STRONG_UNIQUE
    assert rep_guarded.summary["comparators_proven_safe"] == 1


# ---------------------------------------------------------------------------
# 4. Phase 9 Regression: O1 Bit-Gap Uniqueness, Wrapper Comparator Scanner & --strict-timeout
# ---------------------------------------------------------------------------
def test_o1_gap_distinct_powers_of_2_proves_uniqueness_fast() -> None:
    from unsat_zk.r1cs import CircuitBuilder

    b = CircuitBuilder("AliasCheckGapStyle", field_prime=BN254_SCALAR_FIELD)
    inp = b.add_input("in")
    lc: dict[int, int] = {}
    for exp in range(135):
        if exp == 127:
            continue
        bid = b.add_intermediate(f"n2b.out[{exp}]")
        b.add_boolean(bid)
        lc[bid] = (1 << exp) % BN254_SCALAR_FIELD
    b.add_linear_eq(lc, {inp: 1})

    rep = verify_circuit(b.build(), check_strong_uniqueness=True, timeout_ms=5_000)
    assert rep.status == VerificationStatus.PROVEN_STRONG_UNIQUE
    assert rep.solve_time_sec < 2.0


def test_scanner_skips_comparator_wrapper_templates_and_keeps_app_recall() -> None:
    wrapper_src = """
    pragma circom 2.0.0;
    template GreaterThan(n) {
        signal input in[2];
        signal output out;
        component lt = LessThan(n);
        lt.in[0] <== in[1];
        lt.in[1] <== in[0];
        out <== lt.out;
    }
    """
    _, f_wrap = scan_circom_source(wrapper_src, file_path="comparators.circom")
    assert f_wrap == []

    app_src = """
    pragma circom 2.0.0;
    template BalanceCheck() {
        signal input bal;
        signal input amt;
        signal output ok;
        component lt = LessThan(64);
        lt.in[0] <== amt;
        lt.in[1] <== bal;
        ok <== lt.out;
    }
    """
    _, f_app = scan_circom_source(app_src, file_path="app.circom")
    assert any(f.rule_id == "UNSAT-SCAN-UNGUARDED-COMPARATOR" for f in f_app)


def test_cli_strict_timeout_option_parses_cleanly() -> None:
    from unsat_zk.cli import build_parser

    args = build_parser().parse_args(["verify", "circuit.r1cs", "--strict-timeout", "--timeout", "5"])
    assert args.strict_timeout is True
    assert args.timeout == 5.0


# ---------------------------------------------------------------------------
# 5. v0.1.1 Regression: --O1 Eliminated main.* I/O Wires & pragma custom_templates
# ---------------------------------------------------------------------------
def test_precompiled_o1_eliminated_main_input_returns_inconclusive(tmp_path: Path) -> None:
    """Pre-compiled .r1cs + .sym with witness_idx == -1 on main.in MUST NOT emit a false VULNERABLE verdict."""
    from unsat_zk.r1cs import CircuitBuilder

    # Simulate an --O1 R1CS where `out <== in` merged `main.in` into `main.out` (wire 1)
    # and shifted wire 2 to an internal bit while nPrvIn = 1 in the R1CS header.
    b = CircuitBuilder("PassThroughRange8", field_prime=BN254_SCALAR_FIELD)
    out_w = b.add_output("out")
    shifted_bit0 = b.add_input("n2b.out[0]")
    lc: dict[int, int] = {shifted_bit0: 1}
    b.add_boolean(shifted_bit0)
    for i in range(1, 8):
        bid = b.add_intermediate(f"n2b.out[{i}]")
        b.add_boolean(bid)
        lc[bid] = 1 << i
    b.add_linear_eq(lc, {out_w: 1})

    r1cs_p = tmp_path / "pass_o1.r1cs"
    sym_p = tmp_path / "pass_o1.sym"
    write_r1cs_binary(b.build(), r1cs_p, sym_path=sym_p)
    # Inject Circom --O1 eliminated top-level `main.in` entry (wire_id = -1)
    orig_sym = sym_p.read_text(encoding="utf-8")
    sym_p.write_text("1,1,1,main.out\n2,-1,1,main.in\n" + orig_sym, encoding="utf-8")

    ir = load_r1cs_binary(r1cs_p, sym_path=sym_p)
    assert ir.metadata["o1_io_wire_eliminated"] is True
    assert "main.in" in ir.metadata["eliminated_main_signals"]

    rep = verify_circuit(ir, target_path=str(r1cs_p))
    assert rep.status == VerificationStatus.INCONCLUSIVE_O1_WIRE_ELIMINATED
    assert rep.is_vulnerable is False
    assert rep.findings == []
    assert "--O0" in rep.summary["diagnostic"]

    out_json = tmp_path / "o1_out.json"
    rc = cli_main(["verify", str(r1cs_p), "--format", "json", "--out", str(out_json), "--fail-on-findings"])
    assert rc == 0
    payload = json.loads(out_json.read_text(encoding="utf-8"))
    assert payload["status"] == "INCONCLUSIVE_O1_WIRE_ELIMINATED"


@pytest.mark.skipif(
    resolve_circom_binary() is None,
    reason="circom compiler not installed in PATH / UNSAT_CIRCOM_BIN",
)
def test_live_circom_o1_passthrough_auto_falls_back_to_o0(tmp_path: Path) -> None:
    """When compiling a .circom with `out <== in` under --O1, auto-fallback to --O0 proves PROVEN_STRONG_UNIQUE."""
    src = """
    pragma circom 2.0.0;
    template Range8Pass() {
        signal input in;
        signal output out;
        signal bits[8];
        var lc = 0;
        var e2 = 1;
        for (var i = 0; i < 8; i++) {
            bits[i] <-- (in >> i) & 1;
            bits[i] * (bits[i] - 1) === 0;
            lc += bits[i] * e2;
            e2 = e2 + e2;
        }
        lc === in;
        out <== in;
    }
    component main = Range8Pass();
    """
    circom_p = tmp_path / "range8_pass.circom"
    circom_p.write_text(src, encoding="utf-8")

    ir = compile_circom_to_ir(circom_p, opt_level="O1")
    assert ir.metadata.get("auto_fallback_from_opt") == "--O1"
    assert ir.metadata.get("circom_opt_level") == "--O0"

    rep = verify_circuit(ir, target_path=str(circom_p))
    assert rep.status == VerificationStatus.PROVEN_STRONG_UNIQUE
    assert rep.is_vulnerable is False
    assert rep.findings == []
    assert rep.summary.get("auto_fallback_from_opt") == "--O1"


def test_pragma_custom_templates_skipped_cleanly_in_scan_and_verify(tmp_path: Path) -> None:
    """Circom 2.1+ `pragma custom_templates;` files MUST be skipped cleanly (0 FPs) in both scan and verify."""
    from unsat_zk.scanner import detect_custom_templates_in_file, detect_custom_templates_pragma, scan_path

    lib_src = """
    pragma circom 2.1.0;
    pragma custom_templates;
    template custom PlonkGate() {
        signal input in[2];
        signal output out;
    }
    """
    wrapper_src = """
    pragma circom 2.1.0;
    include "./plonk_gate.circom";
    template MainGate() {
        signal input a[2];
        signal output y;
        component g = PlonkGate();
        g.in[0] <== a[0];
        g.in[1] <== a[1];
        y <== g.out;
    }
    component main = MainGate();
    """
    lib_p = tmp_path / "plonk_gate.circom"
    wrap_p = tmp_path / "main_gate.circom"
    lib_p.write_text(lib_src, encoding="utf-8")
    wrap_p.write_text(wrapper_src, encoding="utf-8")

    assert detect_custom_templates_pragma(lib_src) is True
    assert len(detect_custom_templates_in_file(wrap_p)) >= 1

    # Scanner skips custom-gate files cleanly
    scan_rep = scan_path(tmp_path)
    assert "plonk_gate.circom" in scan_rep.skipped_custom_gate_files
    assert scan_rep.findings == []

    # Verifier returns SKIPPED_CUSTOM_GATES_NON_R1CS with exit code 0 (even with --fail-on-findings)
    out_json = tmp_path / "custom_verify.json"
    rc = cli_main(["verify", str(wrap_p), "--format", "json", "--out", str(out_json), "--fail-on-findings"])
    assert rc == 0
    payload = json.loads(out_json.read_text(encoding="utf-8"))
    assert payload["status"] == "SKIPPED_CUSTOM_GATES_NON_R1CS"
    assert payload["is_vulnerable"] is False
    assert payload["findings"] == []


def test_safe_ast_int_expr_evaluator_no_eval_and_rejects_pow_or_calls() -> None:
    """Confirm `parse_circom_subset` evaluates safe integer arithmetic via AST and rejects `**` / calls."""
    from unsat_zk.r1cs import parse_circom_subset

    # Verify `eval(` is completely absent from src/unsat_zk/r1cs.py
    r1cs_src = (Path(__file__).resolve().parents[1] / "src" / "unsat_zk" / "r1cs.py").read_text(encoding="utf-8")
    assert "eval(" not in r1cs_src

    # Safe loop/array arithmetic (+, -, *, //, %, <<, >>, &, |, ^, unary -) parses cleanly
    safe_template = """
    pragma circom 2.1.6;
    template SafeArith(n) {
        signal input x[(1 << 2) - (n % 2)];
        signal output y[n + 1];
        for (var i = 0; i < (n + (2 >> 1)); i++) {
            y[i] <== x[i & 1] * x[i | 0];
        }
    }
    """
    ir = parse_circom_subset(safe_template, template_args=(2,))
    assert ir.num_constraints == 3

    # Exponentiation `**` DoS expression MUST be rejected
    pow_template = """
    pragma circom 2.1.6;
    template PowDos() {
        signal input x[2 ** 20];
        signal output y;
        y <== x[0];
    }
    """
    with pytest.raises(ValueError, match="Exponentiation"):
        parse_circom_subset(pow_template)

    # Arbitrary function calls MUST be rejected
    call_template = """
    pragma circom 2.1.6;
    template CallInject() {
        signal input x[__import__('os').system('echo hi')];
        signal output y;
        y <== x[0];
    }
    """
    with pytest.raises(ValueError, match="Unsupported AST node"):
        parse_circom_subset(call_template)

    # Excessive bit-shift (> 512) MUST be rejected
    shift_template = """
    pragma circom 2.1.6;
    template HugeShift() {
        signal input x[1 << 1000];
        signal output y;
        y <== x[0];
    }
    """
    with pytest.raises(ValueError, match="Bit-shift out of safe bounds"):
        parse_circom_subset(shift_template)

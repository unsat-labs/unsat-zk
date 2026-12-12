"""Unsat: Z3 Formal Verification Engine for Circom and R1CS Circuits."""

from __future__ import annotations

__version__ = "0.1.1"

from unsat_zk.comparators import (
    ComparatorCheckResult,
    DetectedComparator,
    check_comparator_domain_bounds,
    detect_comparator_components,
)
from unsat_zk.prover import (
    Counterexample,
    Finding,
    Severity,
    StaticPropagationResult,
    VerificationReport,
    VerificationStatus,
    Z3FiniteFieldBackend,
    run_static_propagation,
    verify_circuit,
    verify_r1cs_witness_mod_p,
)
from unsat_zk.r1cs import (
    BLS12_381_SCALAR_FIELD,
    BN254_SCALAR_FIELD,
    CircuitBuilder,
    CircuitIR,
    R1CSConstraint,
    SignalDef,
    SignalKind,
    compile_circom_to_ir,
    load_circuit,
    load_r1cs_binary,
    load_snarkjs_r1cs_json,
    parse_circom_subset,
    parse_r1cs_binary,
    write_r1cs_binary,
)
from unsat_zk.sarif import (
    findings_to_sarif,
    scan_report_to_sarif,
    verification_report_to_sarif,
)
from unsat_zk.scanner import (
    ScanReport,
    detect_custom_templates_in_file,
    detect_custom_templates_pragma,
    scan_circom_source,
    scan_path,
)
from unsat_zk.sym_parser import SymEntry, SymTable, load_sym_file, parse_sym_text

__all__ = [
    "__version__",
    "BN254_SCALAR_FIELD",
    "BLS12_381_SCALAR_FIELD",
    "CircuitBuilder",
    "CircuitIR",
    "ComparatorCheckResult",
    "Counterexample",
    "DetectedComparator",
    "Finding",
    "R1CSConstraint",
    "ScanReport",
    "Severity",
    "SignalDef",
    "SignalKind",
    "StaticPropagationResult",
    "SymEntry",
    "SymTable",
    "VerificationReport",
    "VerificationStatus",
    "Z3FiniteFieldBackend",
    "check_comparator_domain_bounds",
    "compile_circom_to_ir",
    "detect_comparator_components",
    "detect_custom_templates_in_file",
    "detect_custom_templates_pragma",
    "findings_to_sarif",
    "load_circuit",
    "load_r1cs_binary",
    "load_snarkjs_r1cs_json",
    "parse_circom_subset",
    "parse_r1cs_binary",
    "parse_sym_text",
    "load_sym_file",
    "run_static_propagation",
    "scan_circom_source",
    "scan_path",
    "scan_report_to_sarif",
    "verification_report_to_sarif",
    "verify_circuit",
    "verify_r1cs_witness_mod_p",
    "write_r1cs_binary",
]

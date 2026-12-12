"""SARIF 2.1.0, JSON, and Terminal Table Formatters for ``unsat-zk``.

Emits GitHub Code Scanning compliant SARIF 2.1.0 documents so ZK teams can run
``unsat verify`` and ``unsat scan`` directly inside GitHub Actions pipelines.
"""

from __future__ import annotations

import json
from typing import Any, Sequence

from unsat_zk import __version__
from unsat_zk.prover import Finding, Severity, VerificationReport
from unsat_zk.scanner import ScanReport

SARIF_SCHEMA_URL = "https://json.schemastore.org/sarif-2.1.0.json"
TOOL_INFO_URI = "https://github.com/unsat-labs/unsat-zk"

_RULE_CATALOG: dict[str, dict[str, Any]] = {
    "UNSAT-FIELD-ALIASING": {
        "name": "FieldAliasing",
        "short": "Field aliasing in bit-decomposition (2^n >= p)",
        "full": "Two distinct valid binary decompositions exist for the same prime-field element because 2^n >= p.",
        "level": "error",
        "tags": ["security", "zk", "circom", "r1cs", "field-aliasing"],
    },
    "UNSAT-NONDETERMINISTIC-OUTPUT": {
        "name": "OutputNonDeterminism",
        "short": "Under-constrained circuit output (non-deterministic witness)",
        "full": "Z3 synthesized two distinct valid R1CS witnesses sharing identical inputs but producing different outputs.",
        "level": "error",
        "tags": ["security", "zk", "circom", "r1cs", "under-constrained"],
    },
    "UNSAT-UNBOUNDED-COMPARATOR": {
        "name": "UnboundedComparator",
        "short": "Bit-bounded comparator vulnerable to prime-field wrap-around",
        "full": "A finite-field comparator outputs 1 while the unsigned integer relation over [0, p) is inverted.",
        "level": "error",
        "tags": ["security", "zk", "circom", "r1cs", "comparator-overflow"],
    },
    "UNSAT-DANGLING-SIGNAL": {
        "name": "DanglingSignal",
        "short": "Declared signal absent from all R1CS constraints",
        "full": "One or more declared signals never appear in any R1CS constraint and can take arbitrary field values.",
        "level": "error",
        "tags": ["security", "zk", "r1cs"],
    },
    "UNSAT-ARROW-UNCONSTRAINED": {
        "name": "UnconstrainedArrowAssignment",
        "short": "Witness-only `<--` signal not determined by constraints",
        "full": "A signal assigned via `<--` is not uniquely determined by R1CS constraints.",
        "level": "error",
        "tags": ["security", "zk", "circom"],
    },
    "UNSAT-INTERNAL-MALLEABILITY": {
        "name": "InternalWitnessMalleability",
        "short": "Internal witness signal malleable under fixed inputs and outputs",
        "full": "Two distinct valid witnesses share identical inputs and outputs yet differ on internal signal values.",
        "level": "warning",
        "tags": ["security", "zk", "r1cs", "malleability"],
    },
    "UNSAT-SCAN-ARROW-WITHOUT-CONSTRAINT": {
        "name": "ScanArrowWithoutConstraint",
        "short": "Witness-only `<--` assignment without matching `===`/`<==` constraint",
        "full": "Static Circom pre-scan detected `<--` assignment to a signal unreferenced in template constraints.",
        "level": "error",
        "tags": ["security", "zk", "circom", "static-analysis"],
    },
    "UNSAT-SCAN-FIELD-ALIASING-RISK": {
        "name": "ScanFieldAliasingRisk",
        "short": "High bit-width `Num2Bits(>=254)` without `AliasCheck`",
        "full": "Static Circom pre-scan detected a bit decomposition exceeding BN254 scalar field bit-width without aliasing protection.",
        "level": "error",
        "tags": ["security", "zk", "circom", "field-aliasing"],
    },
    "UNSAT-SCAN-UNGUARDED-COMPARATOR": {
        "name": "ScanUnguardedComparator",
        "short": "Comparator without local `Num2Bits` input range check",
        "full": "Static Circom pre-scan detected a bit-bounded comparator with no visible local range check.",
        "level": "warning",
        "tags": ["security", "zk", "circom", "comparator-overflow"],
    },
    "UNSAT-SCAN-ASSERT-NOT-CONSTRAINT": {
        "name": "ScanAssertNotConstraint",
        "short": "Witness-time `assert()` on signals emits zero R1CS constraints",
        "full": "Circom `assert()` statements execute only during witness generation and are not verified by the SNARK.",
        "level": "note",
        "tags": ["security", "zk", "circom", "best-practice"],
    },
}


def _severity_to_sarif_level(sev: Severity) -> str:
    if sev in (Severity.CRITICAL, Severity.HIGH):
        return "error"
    if sev == Severity.MEDIUM:
        return "warning"
    return "note"


def _severity_to_security_score(sev: Severity) -> str:
    return {
        Severity.CRITICAL: "9.5",
        Severity.HIGH: "8.0",
        Severity.MEDIUM: "5.5",
        Severity.LOW: "3.0",
        Severity.INFO: "1.0",
    }.get(sev, "5.0")


def findings_to_sarif(
    findings: Sequence[Finding],
    *,
    default_artifact_uri: str = "circuit.r1cs",
) -> dict[str, Any]:
    """Convert a list of ``Finding`` objects into a valid SARIF 2.1.0 dictionary."""
    used_rule_ids = sorted({f.rule_id for f in findings})
    rules: list[dict[str, Any]] = []
    for rid in used_rule_ids:
        meta = _RULE_CATALOG.get(
            rid,
            {
                "name": rid,
                "short": rid,
                "full": f"Unsat verification rule {rid}",
                "level": "warning",
                "tags": ["security", "zk"],
            },
        )
        rules.append({
            "id": rid,
            "name": meta["name"],
            "shortDescription": {"text": meta["short"]},
            "fullDescription": {"text": meta["full"]},
            "defaultConfiguration": {"level": meta["level"]},
            "properties": {
                "tags": meta["tags"],
                "precision": "very-high" if not rid.startswith("UNSAT-SCAN-") else "medium",
            },
        })

    results: list[dict[str, Any]] = []
    for f in findings:
        uri = (f.file_path or default_artifact_uri).replace("\\", "/")
        start_line = max(1, int(f.line_start))
        end_line = max(start_line, int(f.line_end))
        props: dict[str, Any] = {
            "findingId": f.finding_id,
            "severity": f.severity.value,
            "security-severity": _severity_to_security_score(f.severity),
            "affectedSignals": list(f.affected_signals),
        }
        if f.counterexample is not None:
            props["independentlyVerifiedModP"] = f.counterexample.independently_verified_mod_p
            props["sharedInputs"] = dict(f.counterexample.shared_inputs)
            props["differingOutputs"] = list(f.counterexample.differing_outputs)

        results.append({
            "ruleId": f.rule_id,
            "level": _severity_to_sarif_level(f.severity),
            "message": {
                "text": f"{f.title}. {f.description}" + (f" Recommendation: {f.recommendation}" if f.recommendation else "")
            },
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": uri},
                        "region": {"startLine": start_line, "endLine": end_line},
                    }
                }
            ],
            "properties": props,
        })

    return {
        "$schema": SARIF_SCHEMA_URL,
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "Unsat",
                        "semanticVersion": __version__,
                        "informationUri": TOOL_INFO_URI,
                        "rules": rules,
                    }
                },
                "results": results,
            }
        ],
    }


def verification_report_to_sarif(report: VerificationReport) -> str:
    payload = findings_to_sarif(report.findings, default_artifact_uri=report.target_path or report.target_name)
    return json.dumps(payload, indent=2)


def scan_report_to_sarif(report: ScanReport) -> str:
    payload = findings_to_sarif(report.findings, default_artifact_uri=report.root_path)
    return json.dumps(payload, indent=2)


def format_table(headers: Sequence[str], rows: Sequence[Sequence[str]]) -> str:
    widths = [len(h) for h in headers]
    for row in rows:
        for i, cell in enumerate(row):
            widths[i] = max(widths[i], len(str(cell)))
    sep = "+-" + "-+-".join("-" * w for w in widths) + "-+"
    lines = [
        sep,
        "| " + " | ".join(str(headers[i]).ljust(widths[i]) for i in range(len(headers))) + " |",
        sep,
    ]
    for row in rows:
        lines.append("| " + " | ".join(str(row[i]).ljust(widths[i]) for i in range(len(headers))) + " |")
    lines.append(sep)
    return "\n".join(lines)


def format_verification_text(report: VerificationReport) -> str:
    lines: list[str] = [
        f"=== UNSAT FORMAL VERIFICATION · {report.target_name} ===",
        f"Status:      {report.status.value}",
        f"Signals:     {report.num_signals} (inputs={report.num_inputs}, outputs={report.num_outputs})",
        f"Constraints: {report.num_constraints}",
        f"Field Prime: {report.field_prime[:24]}... ({int(report.field_prime).bit_length()} bits)",
        f"Solve Time:  {report.solve_time_sec:.4f}s",
        f"Comparators: checked={report.summary.get('comparators_checked', 0)}, "
        f"vulnerable={report.summary.get('comparators_vulnerable', 0)}, "
        f"proven_safe={report.summary.get('comparators_proven_safe', 0)}",
    ]
    if report.summary.get("auto_fallback_from_opt"):
        lines.append(
            f"Note:        Auto-recompiled from {report.summary['auto_fallback_from_opt']} to --O0 "
            f"(eliminated top-level main.* I/O wire detected)."
        )
    if report.findings:
        lines.append("")
        rows = [
            [
                f.finding_id,
                f.severity.value,
                f.rule_id,
                "YES" if (f.counterexample and f.counterexample.independently_verified_mod_p) else "-",
                f.title[:68],
            ]
            for f in report.findings
        ]
        lines.append(format_table(["ID", "Severity", "Rule", "Mod-p OK", "Title"], rows))
    elif report.summary.get("diagnostic"):
        lines.append(f"\nDiagnostic:  {report.summary['diagnostic']}")
    else:
        lines.append("\nNo soundness vulnerabilities found.")
    return "\n".join(lines)


def format_scan_text(report: ScanReport) -> str:
    lines: list[str] = [
        f"=== UNSAT CIRCOM STATIC SCAN · {report.root_path} ===",
        f"Files Scanned: {report.files_scanned} | Templates: {report.templates_scanned} | Findings: {len(report.findings)}",
    ]
    if report.skipped_custom_gate_files:
        lines.append(
            f"Skipped Custom-Gate Files (pragma custom_templates, non-R1CS): "
            f"{len(report.skipped_custom_gate_files)}"
        )
    if report.findings:
        lines.append("")
        rows = [
            [
                f.finding_id,
                f.severity.value,
                f.rule_id,
                f"{f.file_path}:{f.line_start}",
                f.title[:64],
            ]
            for f in report.findings
        ]
        lines.append(format_table(["ID", "Severity", "Rule", "Location", "Title"], rows))
    else:
        lines.append("\nNo static risk patterns detected.")
    return "\n".join(lines)

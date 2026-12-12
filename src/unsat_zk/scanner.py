"""Fast Circom Source-Level Static Risk Pre-Scanner.

Scans ``.circom`` files or repositories before invoking Z3 to highlight high-risk
patterns such as unconstrained witness assignments (``<--``), ``Num2Bits(>=254)``
field-aliasing candidates, unguarded comparators, and witness-only ``assert()``
checks that emit zero R1CS constraints.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import re
from typing import Any, Sequence

from unsat_zk.prover import Finding, Severity

_SKIP_DIRS = frozenset({".git", ".venv", "venv", "node_modules", "__pycache__", ".pytest_cache"})
_TEST_DIRS = frozenset({"test", "tests", "mock", "mocks"})

_CUSTOM_TEMPLATES_PRAGMA_RE = re.compile(r"\bpragma\s+custom_templates\s*;")
_CUSTOM_TEMPLATE_DECL_RE = re.compile(r"\btemplate\s+custom\s+[A-Za-z_]\w*\s*\(")
_INCLUDE_RE = re.compile(r'\binclude\s+"([^"]+)"\s*;')
_TEMPLATE_RE = re.compile(r"\btemplate\s+([A-Za-z_]\w*)\s*\(([^)]*)\)\s*\{", re.DOTALL)
_ARROW_LHS_RE = re.compile(r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*<--")
_CONSTRAINT_LINE_RE = re.compile(r"[^;\n]*(?:===|<==)[^;\n]*")
_NUM2BITS_CONST_RE = re.compile(r"\bNum2Bits\s*\(\s*(\d+)\s*\)")
_COMPARATOR_RE = re.compile(r"\b(LessThan|GreaterThan|LessEqThan|GreaterEqThan)\s*\(\s*([^)]+)\)")
_ASSERT_CALL_RE = re.compile(r"\bassert\s*\(([^;]+)\)\s*;")


@dataclass
class ScanReport:
    """Aggregated result of ``unsat scan <path>``."""

    root_path: str
    files_scanned: int
    templates_scanned: int
    findings: list[Finding] = field(default_factory=list)
    skipped_custom_gate_files: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": "1.0.0",
            "tool": "unsat-zk",
            "mode": "circom_static_scan",
            "root_path": self.root_path,
            "files_scanned": self.files_scanned,
            "templates_scanned": self.templates_scanned,
            "skipped_custom_gate_files": list(self.skipped_custom_gate_files),
            "summary": {
                "total_findings": len(self.findings),
                "critical": sum(1 for f in self.findings if f.severity == Severity.CRITICAL),
                "high": sum(1 for f in self.findings if f.severity == Severity.HIGH),
                "medium": sum(1 for f in self.findings if f.severity == Severity.MEDIUM),
                "low": sum(1 for f in self.findings if f.severity == Severity.LOW),
                "skipped_custom_gate_files": len(self.skipped_custom_gate_files),
            },
            "findings": [f.to_dict() for f in self.findings],
        }


def _strip_comments_keep_lines(source: str) -> str:
    def _block_repl(m: re.Match[str]) -> str:
        return "\n" * m.group(0).count("\n")

    no_block = re.sub(r"/\*.*?\*/", _block_repl, source, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


def _match_brace(text: str, open_idx: int) -> int:
    depth = 0
    for i in range(open_idx, len(text)):
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return i
    return len(text) - 1


def _line_at(text: str, offset: int) -> int:
    return text.count("\n", 0, max(0, offset)) + 1


def detect_custom_templates_pragma(source: str) -> bool:
    """Return True if Circom source declares Circom 2.1+ Plonkish ``pragma custom_templates;`` or ``template custom``."""
    clean = _strip_comments_keep_lines(source)
    return bool(
        _CUSTOM_TEMPLATES_PRAGMA_RE.search(clean)
        or _CUSTOM_TEMPLATE_DECL_RE.search(clean)
    )


def detect_custom_templates_in_file(
    circom_path: str | Path,
    *,
    include_dirs: Sequence[str | Path] = (),
    max_files: int = 128,
) -> list[str]:
    """Return list of file paths (entrypoint or transitively included) using ``pragma custom_templates;``."""
    start = Path(circom_path).expanduser().resolve()
    if not start.is_file():
        return []

    inc_paths = [Path(d).expanduser().resolve() for d in include_dirs if Path(d).expanduser().is_dir()]
    visited: set[Path] = set()
    queue: list[Path] = [start]
    matched: list[str] = []

    while queue and len(visited) < max_files:
        cur = queue.pop(0)
        if cur in visited or not cur.is_file():
            continue
        visited.add(cur)
        src = cur.read_text(encoding="utf-8", errors="ignore")
        clean = _strip_comments_keep_lines(src)
        if _CUSTOM_TEMPLATES_PRAGMA_RE.search(clean) or _CUSTOM_TEMPLATE_DECL_RE.search(clean):
            matched.append(cur.name if cur == start else str(cur))
        for inc_m in _INCLUDE_RE.finditer(clean):
            raw_inc = inc_m.group(1).strip()
            candidates = [cur.parent / raw_inc] + [d / raw_inc for d in inc_paths]
            for cand in candidates:
                resolved = cand.resolve()
                if resolved.is_file() and resolved not in visited:
                    queue.append(resolved)
                    break

    return matched


def scan_circom_source(
    source: str,
    *,
    file_path: str = "<memory>.circom",
    start_index: int = 1,
) -> tuple[int, list[Finding]]:
    """Scan one Circom source string and return ``(templates_scanned, findings)``."""
    clean = _strip_comments_keep_lines(source)
    if _CUSTOM_TEMPLATES_PRAGMA_RE.search(clean) or _CUSTOM_TEMPLATE_DECL_RE.search(clean):
        return 0, []
    findings: list[Finding] = []
    templates_scanned = 0
    idx = start_index

    def _next_id() -> str:
        nonlocal idx
        fid = f"UNSAT-SCAN-{idx:03d}"
        idx += 1
        return fid

    pos = 0
    while True:
        m = _TEMPLATE_RE.search(clean, pos)
        if not m:
            break
        templates_scanned += 1
        tname = m.group(1)
        open_b = m.end() - 1
        end_b = _match_brace(clean, open_b)
        body = clean[open_b + 1 : end_b]
        body_off = open_b + 1
        t_line_start = _line_at(clean, m.start())
        t_line_end = _line_at(clean, end_b)
        pos = end_b + 1

        # Collect all identifiers appearing in `===` or `<==` constraint statements
        constrained_text = "\n".join(_CONSTRAINT_LINE_RE.findall(body))
        constrained_idents = set(re.findall(r"\b[A-Za-z_]\w*\b", constrained_text))
        # Also include signals wired into subcomponent `.in` inputs (e.g., `c.in <== sig;`)
        # Already covered by `<==` above!

        # 1. Witness-only `<--` without any `===` / `<==` referencing that signal
        seen_arrow_bases: set[str] = set()
        for am in _ARROW_LHS_RE.finditer(body):
            raw_sig = am.group(1)
            base_sig = raw_sig.split("[", 1)[0]
            if base_sig in seen_arrow_bases:
                continue
            seen_arrow_bases.add(base_sig)
            if base_sig not in constrained_idents:
                ln = _line_at(clean, body_off + am.start())
                findings.append(
                    Finding(
                        finding_id=_next_id(),
                        rule_id="UNSAT-SCAN-ARROW-WITHOUT-CONSTRAINT",
                        severity=Severity.HIGH,
                        title=f"Witness-only `<--` assignment to `{raw_sig}` without `===`/`<==` in `{tname}`",
                        description=(
                            f"Template `{tname}` assigns `{raw_sig}` using `<--` at line {ln}, "
                            f"and `{base_sig}` never appears in a `===` or `<==` constraint in `{tname}`. "
                            f"Run `unsat verify` on the compiled R1CS to prove whether `{base_sig}` is unconstrained."
                        ),
                        affected_signals=[raw_sig],
                        recommendation="Replace `<--` with `<==` or add an explicit `===` constraint.",
                        file_path=file_path,
                        line_start=ln,
                        line_end=ln,
                        metadata={"template": tname},
                    )
                )

        # 2. Num2Bits(n) with constant n >= 254 without AliasCheck / Num2Bits_strict
        has_alias_guard = bool(re.search(r"\b(?:AliasCheck|Num2Bits_strict)\b", body))
        for nm in _NUM2BITS_CONST_RE.finditer(body):
            n_bits = int(nm.group(1))
            if n_bits >= 254 and not has_alias_guard:
                ln = _line_at(clean, body_off + nm.start())
                findings.append(
                    Finding(
                        finding_id=_next_id(),
                        rule_id="UNSAT-SCAN-FIELD-ALIASING-RISK",
                        severity=Severity.CRITICAL,
                        title=f"Potential BN254 Field Aliasing: `Num2Bits({n_bits})` without `AliasCheck` in `{tname}`",
                        description=(
                            f"Template `{tname}` instantiates `Num2Bits({n_bits})` at line {ln} without "
                            f"`AliasCheck` or `Num2Bits_strict`. Since 2^{n_bits} > p_BN254, inputs `x` and `x + p` "
                            f"may both admit valid bit decompositions."
                        ),
                        affected_signals=[f"Num2Bits({n_bits})"],
                        recommendation="Use `Num2Bits_strict()` or `Num2Bits(253)` when canonical uniqueness is required.",
                        file_path=file_path,
                        line_start=ln,
                        line_end=ln,
                        metadata={"template": tname, "bit_width": n_bits},
                    )
                )

        # 3. Comparator instantiation in template lacking any Num2Bits/RangeCheck call
        # Skip thin comparator primitive wrappers themselves (e.g., `template GreaterThan(n)` delegating to `LessThan(n)`).
        is_comparator_wrapper = bool(
            re.fullmatch(r"(?:LessThan|GreaterThan|LessEqThan|GreaterEqThan)\w*", tname)
            and re.search(r"\bsignal\s+input\s+in\s*\[\s*2\s*\]", body)
        )
        has_range_check = bool(
            re.search(r"\b(?:Num2Bits|Num2Bits_strict|RangeProof|RangeCheck|Bits2Num)\b", body)
        )
        if not is_comparator_wrapper:
            for cm in _COMPARATOR_RE.finditer(body):
                comp_name = cm.group(1)
                comp_arg = cm.group(2).strip()
                if not has_range_check:
                    ln = _line_at(clean, body_off + cm.start())
                    findings.append(
                        Finding(
                            finding_id=_next_id(),
                            rule_id="UNSAT-SCAN-UNGUARDED-COMPARATOR",
                            severity=Severity.MEDIUM,
                            title=f"Comparator `{comp_name}({comp_arg})` in `{tname}` without local `Num2Bits` range check",
                            description=(
                                f"Template `{tname}` instantiates `{comp_name}({comp_arg})` at line {ln} with no "
                                f"visible `Num2Bits` range guard in the same template. Verify full-circuit bounds "
                                f"semantically with `unsat verify`."
                            ),
                            affected_signals=[f"{comp_name}({comp_arg})"],
                            recommendation=f"Ensure both inputs to `{comp_name}({comp_arg})` are range-checked to `< 2^n`.",
                            file_path=file_path,
                            line_start=ln,
                            line_end=ln,
                            metadata={"template": tname, "comparator": comp_name},
                        )
                    )

        # 4. Witness-time `assert(...)` referencing signals (emits zero R1CS constraints)
        declared_sigs = set(
            re.findall(r"\bsignal\s+(?:(?:input|output)\s+)?([A-Za-z_]\w*)", body)
        )
        for asm in _ASSERT_CALL_RE.finditer(body):
            expr = asm.group(1)
            refs = set(re.findall(r"\b[A-Za-z_]\w*\b", expr)) & declared_sigs
            if refs:
                ln = _line_at(clean, body_off + asm.start())
                findings.append(
                    Finding(
                        finding_id=_next_id(),
                        rule_id="UNSAT-SCAN-ASSERT-NOT-CONSTRAINT",
                        severity=Severity.LOW,
                        title=f"Witness-time `assert(...)` on signal(s) {sorted(refs)} in `{tname}` emits 0 R1CS constraints",
                        description=(
                            f"Line {ln} in `{tname}` runs `assert({expr.strip()})` over signal(s) {sorted(refs)}. "
                            f"Circom `assert()` only executes during witness generation and is NOT enforced by the SNARK verifier."
                        ),
                        affected_signals=sorted(refs),
                        recommendation="Enforce security invariants with R1CS constraints (`===` / `<==`), not `assert()`.",
                        file_path=file_path,
                        line_start=ln,
                        line_end=ln,
                        metadata={"template": tname, "line_range": [t_line_start, t_line_end]},
                    )
                )

    return templates_scanned, findings


def scan_path(target_path: str | Path, *, include_tests: bool = False) -> ScanReport:
    """Scan a single ``.circom`` file or recursively scan a directory of ``.circom`` files."""
    root = Path(target_path).expanduser().resolve()
    if not root.exists():
        raise FileNotFoundError(f"Scan path does not exist: {root}")

    circom_files: list[Path] = []
    if root.is_file():
        if root.suffix.lower() == ".circom":
            circom_files.append(root)
    else:
        for fp in sorted(root.rglob("*.circom")):
            rel_parts = [p.lower() for p in fp.relative_to(root).parts]
            if any(seg in _SKIP_DIRS for seg in rel_parts):
                continue
            if not include_tests and any(seg in _TEST_DIRS for seg in rel_parts):
                continue
            if fp.name.startswith("._"):
                continue
            circom_files.append(fp)

    total_templates = 0
    all_findings: list[Finding] = []
    skipped_custom: list[str] = []
    next_idx = 1
    for fp in circom_files:
        rel = fp.name if root.is_file() else fp.relative_to(root).as_posix()
        src = fp.read_text(encoding="utf-8", errors="ignore")
        if detect_custom_templates_pragma(src):
            skipped_custom.append(rel)
            continue
        t_cnt, f_list = scan_circom_source(src, file_path=rel, start_index=next_idx)
        total_templates += t_cnt
        all_findings.extend(f_list)
        next_idx += len(f_list)

    return ScanReport(
        root_path=str(root),
        files_scanned=len(circom_files),
        templates_scanned=total_templates,
        findings=all_findings,
        skipped_custom_gate_files=skipped_custom,
    )

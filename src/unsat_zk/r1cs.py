"""Pure-Python Binary ``.r1cs`` (iden3 v1), snarkjs JSON & Circom IR Loader.

Supports:
  - Native binary ``.r1cs`` (iden3 R1CS v1 binary specification) reading AND writing
    with zero Node.js / ``snarkjs`` runtime dependency.
  - ``snarkjs r1cs export json`` loading (both ``nPubInputs`` and shorthand keys).
  - Optional ``.sym`` signal-hierarchy enrichment via ``unsat_zk.sym_parser``.
  - Optional live ``circom`` compilation (via ``UNSAT_CIRCOM_BIN`` or ``PATH``)
    into an isolated scratch directory, plus a built-in Circom 2.x subset parser
    for standalone single-template ``.circom`` files when ``circom`` is absent.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass, field
from enum import Enum
import io
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
from typing import Any, Mapping, Sequence

from unsat_zk.sym_parser import SymTable, load_sym_file, parse_sym_text

BN254_SCALAR_FIELD: int = (
    21888242871839275222246405745257275088548364400416034343698204186575808495617
)
BLS12_381_SCALAR_FIELD: int = (
    52435875175126190479447740508185965837690552500527637822603658699938581184513
)

R1CS_MAGIC = b"r1cs"


class SignalKind(str, Enum):
    ONE = "ONE"
    INPUT = "INPUT"
    OUTPUT = "OUTPUT"
    INTERMEDIATE = "INTERMEDIATE"


@dataclass(frozen=True)
class SignalDef:
    """Single wire/signal in an R1CS arithmetic circuit."""

    sig_id: int
    name: str
    kind: SignalKind
    assigned_with_arrow: bool = False


@dataclass(frozen=True)
class R1CSConstraint:
    """Quadratic Rank-1 Constraint ``<a, w> * <b, w> == <c, w> (mod p)``."""

    a: dict[int, int]
    b: dict[int, int]
    c: dict[int, int]
    source: str = ""

    def as_tuple(self) -> tuple[dict[int, int], dict[int, int], dict[int, int]]:
        return (self.a, self.b, self.c)

    def referenced_signals(self, prime: int) -> set[int]:
        out: set[int] = set()
        for lc in (self.a, self.b, self.c):
            for sid, coeff in lc.items():
                if sid != 0 and (coeff % prime) != 0:
                    out.add(sid)
        return out


@dataclass
class CircuitIR:
    """Canonical finite-field R1CS arithmetic circuit representation."""

    name: str
    field_prime: int
    signals: list[SignalDef]
    constraints: list[R1CSConstraint]
    arrow_only_signals: set[int] = field(default_factory=set)
    metadata: dict[str, Any] = field(default_factory=dict)

    @property
    def num_signals(self) -> int:
        return len(self.signals)

    @property
    def num_constraints(self) -> int:
        return len(self.constraints)

    @property
    def input_ids(self) -> list[int]:
        return [s.sig_id for s in self.signals if s.kind == SignalKind.INPUT]

    @property
    def output_ids(self) -> list[int]:
        return [s.sig_id for s in self.signals if s.kind == SignalKind.OUTPUT]

    @property
    def intermediate_ids(self) -> list[int]:
        return [s.sig_id for s in self.signals if s.kind == SignalKind.INTERMEDIATE]

    def signal_name(self, sig_id: int) -> str:
        return self.signals[sig_id].name

    def signal_id(self, name: str) -> int:
        for s in self.signals:
            if s.name == name:
                return s.sig_id
        raise KeyError(f"Unknown signal {name!r} in circuit {self.name!r}")

    def constraint_tuples(
        self,
    ) -> list[tuple[dict[int, int], dict[int, int], dict[int, int]]]:
        return [c.as_tuple() for c in self.constraints]


def _clean_lc(terms: Mapping[int, int], prime: int) -> dict[int, int]:
    out: dict[int, int] = {}
    for sid, coeff in terms.items():
        v = int(coeff) % prime
        if v != 0:
            out[int(sid)] = v
    return out


class CircuitBuilder:
    """Ergonomic builder for constructing ``CircuitIR`` instances programmatically."""

    def __init__(self, name: str, field_prime: int = BN254_SCALAR_FIELD) -> None:
        self.name = name
        self.field_prime = int(field_prime)
        self.signals: list[SignalDef] = [SignalDef(0, "one", SignalKind.ONE)]
        self._name_to_id: dict[str, int] = {"one": 0}
        self.constraints: list[R1CSConstraint] = []
        self.arrow_only_signals: set[int] = set()
        self.metadata: dict[str, Any] = {}

    def _add_signal(self, name: str, kind: SignalKind) -> int:
        if name in self._name_to_id:
            raise ValueError(f"Duplicate signal name: {name!r}")
        sid = len(self.signals)
        self.signals.append(SignalDef(sid, name, kind))
        self._name_to_id[name] = sid
        return sid

    def add_input(self, name: str) -> int:
        return self._add_signal(name, SignalKind.INPUT)

    def add_output(self, name: str) -> int:
        return self._add_signal(name, SignalKind.OUTPUT)

    def add_intermediate(self, name: str) -> int:
        return self._add_signal(name, SignalKind.INTERMEDIATE)

    def mark_arrow_assignment(self, sig_id: int) -> None:
        self.arrow_only_signals.add(sig_id)
        old = self.signals[sig_id]
        self.signals[sig_id] = SignalDef(
            old.sig_id, old.name, old.kind, assigned_with_arrow=True
        )

    def add_constraint(
        self,
        a: Mapping[int, int],
        b: Mapping[int, int],
        c: Mapping[int, int],
        source: str = "",
    ) -> None:
        p = self.field_prime
        self.constraints.append(
            R1CSConstraint(_clean_lc(a, p), _clean_lc(b, p), _clean_lc(c, p), source)
        )

    def add_linear_eq(
        self,
        lhs: Mapping[int, int],
        rhs: Mapping[int, int],
        source: str = "",
    ) -> None:
        self.add_constraint({0: 1}, lhs, rhs, source=source)

    def add_boolean(self, sig_id: int, source: str = "") -> None:
        self.add_constraint(
            {sig_id: 1},
            {sig_id: 1, 0: -1},
            {},
            source=source or f"{self.signals[sig_id].name} * ({self.signals[sig_id].name} - 1) === 0",
        )

    def build(self) -> CircuitIR:
        return CircuitIR(
            name=self.name,
            field_prime=self.field_prime,
            signals=list(self.signals),
            constraints=list(self.constraints),
            arrow_only_signals=set(self.arrow_only_signals),
            metadata=dict(self.metadata),
        )


# ---------------------------------------------------------------------------
# Pure-Python Binary `.r1cs` (iden3 R1CS v1) Parser & Writer
# ---------------------------------------------------------------------------
def _read_exact(stream: io.BufferedIOBase | io.BytesIO, n: int) -> bytes:
    buf = stream.read(n)
    if len(buf) != n:
        raise ValueError(f"Unexpected EOF in .r1cs binary (expected {n} bytes, got {len(buf)})")
    return buf


def _read_lc(stream: io.BytesIO, field_size: int, prime: int) -> dict[int, int]:
    (n_terms,) = struct.unpack("<I", _read_exact(stream, 4))
    terms: dict[int, int] = {}
    for _ in range(n_terms):
        (wire_id,) = struct.unpack("<I", _read_exact(stream, 4))
        coeff_raw = int.from_bytes(_read_exact(stream, field_size), "little") % prime
        if coeff_raw != 0:
            terms[wire_id] = (terms.get(wire_id, 0) + coeff_raw) % prime
            if terms[wire_id] == 0:
                terms.pop(wire_id, None)
    return terms


def _build_signals_from_header(
    n_wires: int,
    n_outputs: int,
    n_pub_in: int,
    n_prv_in: int,
    sym_table: SymTable | None = None,
    wire_to_label: Sequence[int] | None = None,
    extra_names: Mapping[int, str] | None = None,
) -> tuple[list[SignalDef], dict[int, list[str]]]:
    sym_names: dict[int, str] = {}
    sym_aliases: dict[int, list[str]] = {}
    if extra_names:
        sym_names.update({int(k): str(v) for k, v in extra_names.items()})
    if sym_table is not None:
        sym_names.update(sym_table.primary_by_wire)
        sym_aliases = {k: list(v) for k, v in sym_table.aliases_by_wire.items()}
        if wire_to_label:
            for wid, lid in enumerate(wire_to_label):
                if wid > 0 and wid not in sym_names and lid in sym_table.name_by_label:
                    sym_names[wid] = sym_table.name_by_label[lid]

    signals: list[SignalDef] = [SignalDef(0, "one", SignalKind.ONE)]
    used_names: set[str] = {"one"}
    in_end = n_outputs + n_pub_in + n_prv_in
    for wid in range(1, n_wires):
        if wid <= n_outputs:
            kind = SignalKind.OUTPUT
            default_name = f"out_{wid - 1}"
        elif wid <= in_end:
            kind = SignalKind.INPUT
            default_name = f"in_{wid - n_outputs - 1}"
        else:
            kind = SignalKind.INTERMEDIATE
            default_name = f"w_{wid}"
        sname = sym_names.get(wid, default_name)
        if sname in used_names:
            sname = f"{sname}_{wid}"
        used_names.add(sname)
        signals.append(SignalDef(wid, sname, kind))
    return signals, sym_aliases


def parse_r1cs_binary(
    data: bytes,
    *,
    name: str = "r1cs_circuit",
    sym_table: SymTable | None = None,
) -> CircuitIR:
    """Parse an iden3 binary ``.r1cs`` (version 1) payload into a ``CircuitIR``."""
    stream = io.BytesIO(data)
    magic = _read_exact(stream, 4)
    if magic != R1CS_MAGIC:
        raise ValueError(f"Invalid .r1cs magic header: {magic!r} (expected {R1CS_MAGIC!r})")

    version, n_sections = struct.unpack("<II", _read_exact(stream, 8))
    if version != 1:
        raise ValueError(f"Unsupported .r1cs binary version: {version} (only v1 is supported)")

    sections: dict[int, bytes] = {}
    for _ in range(n_sections):
        sec_type, sec_size = struct.unpack("<IQ", _read_exact(stream, 12))
        payload = _read_exact(stream, sec_size)
        sections[sec_type] = payload

    if 1 not in sections or 2 not in sections:
        raise ValueError(".r1cs binary is missing mandatory header (section 1) or constraints (section 2)")

    # Section 1: Header
    hdr = io.BytesIO(sections[1])
    (field_size,) = struct.unpack("<I", _read_exact(hdr, 4))
    if field_size <= 0 or field_size > 128:
        raise ValueError(f"Invalid .r1cs field_size: {field_size}")
    prime = int.from_bytes(_read_exact(hdr, field_size), "little")
    n_wires, n_pub_out, n_pub_in, n_prv_in, n_labels, m_constraints = struct.unpack(
        "<IIIIQI", _read_exact(hdr, 28)
    )

    # Section 3 (optional): Wire-to-LabelId map
    wire_to_label: list[int] | None = None
    if 3 in sections and len(sections[3]) >= 8 * n_wires:
        wire_to_label = list(struct.unpack(f"<{n_wires}Q", sections[3][: 8 * n_wires]))

    # Section 2: Constraints
    cstream = io.BytesIO(sections[2])
    constraints: list[R1CSConstraint] = []
    for idx in range(m_constraints):
        a = _read_lc(cstream, field_size, prime)
        b = _read_lc(cstream, field_size, prime)
        c = _read_lc(cstream, field_size, prime)
        constraints.append(R1CSConstraint(a=a, b=b, c=c, source=f"r1cs_c{idx}"))

    signals, sym_aliases = _build_signals_from_header(
        n_wires=n_wires,
        n_outputs=n_pub_out,
        n_pub_in=n_pub_in,
        n_prv_in=n_prv_in,
        sym_table=sym_table,
        wire_to_label=wire_to_label,
    )

    eliminated_main = list(sym_table.eliminated_main_signals) if sym_table is not None else []
    header_io_exceeds_wires = (1 + n_pub_out + n_pub_in + n_prv_in) > n_wires

    return CircuitIR(
        name=name,
        field_prime=prime,
        signals=signals,
        constraints=constraints,
        metadata={
            "source_format": "r1cs_binary_v1",
            "field_size_bytes": field_size,
            "n_pub_out": n_pub_out,
            "n_pub_in": n_pub_in,
            "n_prv_in": n_prv_in,
            "n_labels": n_labels,
            "sym_names_resolved": bool(sym_table is not None and len(sym_table.primary_by_wire) > 0),
            "sym_aliases": sym_aliases,
            "eliminated_main_signals": eliminated_main,
            "header_io_exceeds_wires": header_io_exceeds_wires,
            "o1_io_wire_eliminated": bool(eliminated_main or header_io_exceeds_wires),
        },
    )


def load_r1cs_binary(
    r1cs_path: str | Path,
    *,
    sym_path: str | Path | None = None,
    name: str | None = None,
) -> CircuitIR:
    """Load an iden3 binary ``.r1cs`` file (auto-loading sibling ``.sym`` when present)."""
    from unsat_zk.scanner import detect_custom_templates_in_file

    p = Path(r1cs_path).expanduser().resolve()
    sym_table: SymTable | None = None
    if sym_path is not None:
        sym_table = load_sym_file(sym_path)
    else:
        sibling_sym = p.with_suffix(".sym")
        if sibling_sym.is_file():
            sym_table = load_sym_file(sibling_sym)
    ir = parse_r1cs_binary(p.read_bytes(), name=name or p.stem, sym_table=sym_table)
    sibling_circom = p.with_suffix(".circom")
    if sibling_circom.is_file():
        custom_files = detect_custom_templates_in_file(sibling_circom)
        if custom_files:
            ir.metadata["custom_templates_detected"] = True
            ir.metadata["custom_templates_files"] = custom_files
    return ir


def write_r1cs_binary(
    ir: CircuitIR,
    r1cs_path: str | Path,
    *,
    sym_path: str | Path | None = None,
    n_pub_in: int | None = None,
) -> tuple[Path, Path | None]:
    """Serialize a ``CircuitIR`` into iden3 binary ``.r1cs`` v1 (and optional ``.sym``).

    Reorders wires into standard iden3 layout ``[one, outputs..., inputs..., intermediates...]``
    so any serialized ``.r1cs`` + ``.sym`` pair round-trips losslessly through ``load_r1cs_binary``
    and external tools such as ``snarkjs``.
    """
    p = ir.field_prime
    field_size = max(32, (p.bit_length() + 7) // 8)
    # Round field_size up to multiple of 8 bytes (iden3 convention)
    if field_size % 8 != 0:
        field_size += 8 - (field_size % 8)

    out_ids = ir.output_ids
    in_ids = ir.input_ids
    int_ids = ir.intermediate_ids
    ordered_old_ids = [0] + out_ids + in_ids + int_ids
    old_to_new = {old_id: new_id for new_id, old_id in enumerate(ordered_old_ids)}

    n_wires = len(ordered_old_ids)
    n_pub_out = len(out_ids)
    pub_in_cnt = len(in_ids) if n_pub_in is None else max(0, min(len(in_ids), int(n_pub_in)))
    prv_in_cnt = len(in_ids) - pub_in_cnt

    # Section 1: Header
    hdr = io.BytesIO()
    hdr.write(struct.pack("<I", field_size))
    hdr.write(p.to_bytes(field_size, "little"))
    hdr.write(
        struct.pack(
            "<IIIIQI",
            n_wires,
            n_pub_out,
            pub_in_cnt,
            prv_in_cnt,
            n_wires,
            ir.num_constraints,
        )
    )
    sec1 = hdr.getvalue()

    # Section 2: Constraints
    def _encode_lc(lc: Mapping[int, int]) -> bytes:
        remapped = [(old_to_new[sid], coeff % p) for sid, coeff in lc.items() if (coeff % p) != 0]
        remapped.sort(key=lambda kv: kv[0])
        buf = io.BytesIO()
        buf.write(struct.pack("<I", len(remapped)))
        for wid, coeff in remapped:
            buf.write(struct.pack("<I", wid))
            buf.write(coeff.to_bytes(field_size, "little"))
        return buf.getvalue()

    c_buf = io.BytesIO()
    for c in ir.constraints:
        c_buf.write(_encode_lc(c.a))
        c_buf.write(_encode_lc(c.b))
        c_buf.write(_encode_lc(c.c))
    sec2 = c_buf.getvalue()

    # Section 3: Wire2LabelId map (identity 0..n_wires-1)
    sec3 = struct.pack(f"<{n_wires}Q", *range(n_wires))

    out_buf = io.BytesIO()
    out_buf.write(R1CS_MAGIC)
    out_buf.write(struct.pack("<II", 1, 3))
    for sec_type, payload in ((1, sec1), (2, sec2), (3, sec3)):
        out_buf.write(struct.pack("<IQ", sec_type, len(payload)))
        out_buf.write(payload)

    r1cs_out = Path(r1cs_path)
    r1cs_out.parent.mkdir(parents=True, exist_ok=True)
    r1cs_out.write_bytes(out_buf.getvalue())

    sym_out: Path | None = None
    if sym_path is not None:
        sym_out = Path(sym_path)
        sym_out.parent.mkdir(parents=True, exist_ok=True)
        sym_lines: list[str] = []
        raw_aliases = ir.metadata.get("sym_aliases") or {}
        label_idx = 1
        for new_wid, old_wid in enumerate(ordered_old_ids):
            if new_wid == 0:
                continue
            sig_name = ir.signals[old_wid].name
            aliases = list(raw_aliases.get(old_wid, raw_aliases.get(str(old_wid), [])))
            if sig_name not in aliases:
                aliases.insert(0, sig_name)
            for alias in aliases:
                full = alias if alias.startswith("main.") else f"main.{alias}"
                sym_lines.append(f"{label_idx},{new_wid},0,{full}")
                label_idx += 1
        sym_out.write_text("\n".join(sym_lines) + "\n", encoding="utf-8")

    return r1cs_out, sym_out


# ---------------------------------------------------------------------------
# snarkjs R1CS JSON Loader
# ---------------------------------------------------------------------------
def _parse_field_prime(val: Any) -> int:
    if isinstance(val, int):
        return val
    return int(str(val).strip(), 0)


def load_snarkjs_r1cs_json(
    data_or_path: Mapping[str, Any] | str | Path,
    *,
    name: str = "snarkjs_circuit",
    sym_content: str | Path | None = None,
) -> CircuitIR:
    """Load a circuit from standard ``snarkjs r1cs export json`` format."""
    if isinstance(data_or_path, (str, Path)):
        p = Path(data_or_path).expanduser().resolve()
        raw = json.loads(p.read_text(encoding="utf-8"))
        if name == "snarkjs_circuit":
            name = p.stem
        if sym_content is None and p.with_suffix(".sym").is_file():
            sym_content = p.with_suffix(".sym")
    else:
        raw = dict(data_or_path)

    prime = _parse_field_prime(raw["prime"])
    n_vars = int(raw["nVars"])
    n_outputs = int(raw.get("nOutputs", raw.get("nOut", 0)))
    n_pub_in = int(raw.get("nPubInputs", raw.get("nPubIn", 0)))
    n_prv_in = int(raw.get("nPrvInputs", raw.get("nPrvIn", 0)))
    extra_names = {int(k): str(v) for k, v in raw.get("signalNames", {}).items()}

    sym_table: SymTable | None = None
    if sym_content is not None:
        if isinstance(sym_content, Path):
            sym_table = load_sym_file(sym_content)
        else:
            sym_table = parse_sym_text(str(sym_content))

    signals, sym_aliases = _build_signals_from_header(
        n_wires=n_vars,
        n_outputs=n_outputs,
        n_pub_in=n_pub_in,
        n_prv_in=n_prv_in,
        sym_table=sym_table,
        extra_names=extra_names,
    )

    constraints: list[R1CSConstraint] = []
    for idx, triple in enumerate(raw.get("constraints", [])):
        a_raw, b_raw, c_raw = triple
        a = _clean_lc({int(k): int(v) for k, v in a_raw.items()}, prime)
        b = _clean_lc({int(k): int(v) for k, v in b_raw.items()}, prime)
        c = _clean_lc({int(k): int(v) for k, v in c_raw.items()}, prime)
        constraints.append(R1CSConstraint(a, b, c, source=f"snarkjs_c{idx}"))

    eliminated_main = list(sym_table.eliminated_main_signals) if sym_table is not None else []
    header_io_exceeds_wires = (1 + n_outputs + n_pub_in + n_prv_in) > n_vars

    return CircuitIR(
        name=name,
        field_prime=prime,
        signals=signals,
        constraints=constraints,
        metadata={
            "source_format": "snarkjs_json",
            "sym_names_resolved": bool(sym_table is not None and len(sym_table.primary_by_wire) > 0),
            "sym_aliases": sym_aliases,
            "eliminated_main_signals": eliminated_main,
            "header_io_exceeds_wires": header_io_exceeds_wires,
            "o1_io_wire_eliminated": bool(eliminated_main or header_io_exceeds_wires),
        },
    )


# ---------------------------------------------------------------------------
# Live `circom` Compiler Driver (Optional — Graceful Pure-Python Fallback)
# ---------------------------------------------------------------------------
def resolve_circom_binary(explicit: str | None = None) -> str | None:
    """Resolve ``circom`` executable from explicit arg, ``UNSAT_CIRCOM_BIN``, or ``PATH``."""
    for cand in (explicit, os.environ.get("UNSAT_CIRCOM_BIN", "")):
        if cand and cand.strip():
            p = Path(cand.strip()).expanduser()
            if p.is_file() and os.access(p, os.X_OK):
                return str(p)
            w = shutil.which(cand.strip())
            if w:
                return w
    return shutil.which("circom")


def _build_custom_templates_stub_ir(
    name: str,
    source_file: Path,
    custom_files: Sequence[str],
    field_prime: int = BN254_SCALAR_FIELD,
) -> CircuitIR:
    return CircuitIR(
        name=name,
        field_prime=field_prime,
        signals=[SignalDef(0, "one", SignalKind.ONE)],
        constraints=[],
        metadata={
            "source_format": "circom_custom_templates",
            "source_file": str(source_file),
            "custom_templates_detected": True,
            "custom_templates_files": list(custom_files),
        },
    )


def compile_circom_to_ir(
    circom_path: str | Path,
    *,
    include_dirs: Sequence[str | Path] = (),
    opt_level: str = "O1",
    circom_bin: str | None = None,
    scratch_root: str | Path | None = None,
    timeout_sec: float = 30.0,
    auto_fallback_o0: bool = True,
    prime: str | None = None,
) -> CircuitIR:
    """Compile a ``.circom`` file (with ``component main``) using ``circom`` into ``CircuitIR``.

    Automatically detects Circom 2.1+ ``pragma custom_templates;`` (non-R1CS Plonkish custom
    gates) and automatically recompiles with ``--O0`` when ``--O1``/``--O2`` linear substitution
    eliminates top-level ``main.*`` I/O wires (``witness_idx == -1``).
    """
    from unsat_zk.scanner import detect_custom_templates_in_file

    src_p = Path(circom_path).expanduser().resolve()
    if not src_p.is_file():
        raise FileNotFoundError(f"Circom source file not found: {src_p}")

    custom_files = detect_custom_templates_in_file(src_p, include_dirs=include_dirs)
    if custom_files:
        return _build_custom_templates_stub_ir(src_p.stem, src_p, custom_files)

    exe = resolve_circom_binary(circom_bin)
    if not exe:
        raise FileNotFoundError(
            "circom binary not found in PATH or UNSAT_CIRCOM_BIN; pass a precompiled .r1cs file or install circom."
        )

    opt_flag = f"--{opt_level.upper().lstrip('-')}"
    if opt_flag not in {"--O0", "--O1", "--O2"}:
        opt_flag = "--O1"

    base_tmp = (
        Path(scratch_root).expanduser().resolve()
        if scratch_root is not None
        else (
            Path(os.environ["UNSAT_SCRATCH_DIR"]).expanduser().resolve()
            if os.environ.get("UNSAT_SCRATCH_DIR", "").strip()
            else None
        )
    )
    if base_tmp is not None:
        base_tmp.mkdir(parents=True, exist_ok=True)

    def _run_once(flag: str) -> CircuitIR:
        with tempfile.TemporaryDirectory(prefix="unsat_circom_", dir=str(base_tmp) if base_tmp else None) as tmpdir:
            cmd: list[str] = [exe, str(src_p), "--r1cs", "--sym", flag, "-o", tmpdir]
            if prime:
                cmd.extend(["-p", prime])
            for inc in include_dirs:
                inc_p = Path(inc).expanduser().resolve()
                if inc_p.is_dir():
                    cmd.extend(["-l", str(inc_p)])
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                check=False,
            )
            if proc.returncode != 0:
                raise RuntimeError(
                    f"circom compilation failed (exit {proc.returncode}): {(proc.stderr or proc.stdout).strip()}"
                )
            r1cs_file = Path(tmpdir) / f"{src_p.stem}.r1cs"
            sym_file = Path(tmpdir) / f"{src_p.stem}.sym"
            if not r1cs_file.is_file():
                r1cs_candidates = [p for p in Path(tmpdir).glob("*.r1cs") if not p.name.startswith("._")]
                if not r1cs_candidates:
                    raise RuntimeError("circom exited 0 but emitted no .r1cs artifact.")
                r1cs_file = r1cs_candidates[0]
                sym_file = r1cs_file.with_suffix(".sym")
            compiled_ir = load_r1cs_binary(
                r1cs_file,
                sym_path=sym_file if sym_file.is_file() else None,
                name=src_p.stem,
            )
            compiled_ir.metadata["compiled_with_circom"] = True
            compiled_ir.metadata["circom_opt_level"] = flag
            compiled_ir.metadata["source_file"] = str(src_p)
            return compiled_ir

    ir = _run_once(opt_flag)
    if auto_fallback_o0 and opt_flag in {"--O1", "--O2"} and ir.metadata.get("o1_io_wire_eliminated"):
        eliminated = list(ir.metadata.get("eliminated_main_signals", []))
        ir_o0 = _run_once("--O0")
        ir_o0.metadata["auto_fallback_from_opt"] = opt_flag
        ir_o0.metadata["o1_eliminated_main_signals_trigger"] = eliminated
        return ir_o0
    return ir


# ---------------------------------------------------------------------------
# Built-In Lightweight Circom 2.x Subset Parser (Zero-Dependency Fallback)
# ---------------------------------------------------------------------------
@dataclass
class _PolyExpr:
    lin: dict[int, int] = field(default_factory=dict)
    quad: dict[tuple[int, int], int] = field(default_factory=dict)

    def is_linear(self) -> bool:
        return len(self.quad) == 0

    def is_const(self) -> bool:
        return len(self.quad) == 0 and all(k == 0 for k in self.lin)

    def const_val(self, prime: int) -> int:
        return self.lin.get(0, 0) % prime


def _poly_add(a: _PolyExpr, b: _PolyExpr, prime: int, sign: int = 1) -> _PolyExpr:
    lin = dict(a.lin)
    for k, v in b.lin.items():
        nv = (lin.get(k, 0) + sign * v) % prime
        if nv == 0:
            lin.pop(k, None)
        else:
            lin[k] = nv
    quad = dict(a.quad)
    for k, v in b.quad.items():
        nv = (quad.get(k, 0) + sign * v) % prime
        if nv == 0:
            quad.pop(k, None)
        else:
            quad[k] = nv
    return _PolyExpr(lin, quad)


def _poly_mul(a: _PolyExpr, b: _PolyExpr, prime: int) -> _PolyExpr:
    if a.is_const():
        cv = a.const_val(prime)
        return _PolyExpr(
            lin={k: (v * cv) % prime for k, v in b.lin.items() if (v * cv) % prime != 0},
            quad={k: (v * cv) % prime for k, v in b.quad.items() if (v * cv) % prime != 0},
        )
    if b.is_const():
        return _poly_mul(b, a, prime)
    if not (a.is_linear() and b.is_linear()):
        raise ValueError("Non-quadratic polynomial degree > 2 encountered in Circom subset expression")
    lin: dict[int, int] = {}
    quad: dict[tuple[int, int], int] = {}
    for k1, v1 in a.lin.items():
        for k2, v2 in b.lin.items():
            prod = (v1 * v2) % prime
            if prod == 0:
                continue
            if k1 == 0 and k2 == 0:
                lin[0] = (lin.get(0, 0) + prod) % prime
            elif k1 == 0:
                lin[k2] = (lin.get(k2, 0) + prod) % prime
            elif k2 == 0:
                lin[k1] = (lin.get(k1, 0) + prod) % prime
            else:
                pair = (k1, k2) if k1 <= k2 else (k2, k1)
                quad[pair] = (quad.get(pair, 0) + prod) % prime
    return _PolyExpr(
        lin={k: v for k, v in lin.items() if v != 0},
        quad={k: v for k, v in quad.items() if v != 0},
    )


_TOKEN_RE = re.compile(
    r"\s*(?:(0x[0-9a-fA-F]+|\d+)|([A-Za-z_]\w*(?:\[[^\]]+\])?)|(===|<==|<--|==|!=|<=|>=|<<|>>|\+=|-=|\*=|[+\-*/(),;{}\[\]=]))"
)


def _strip_comments(src: str) -> str:
    src = re.sub(r"/\*.*?\*/", "", src, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", src)


def parse_circom_subset(
    source: str,
    *,
    template_args: Sequence[int] = (),
    field_prime: int = BN254_SCALAR_FIELD,
) -> CircuitIR:
    """Parse a standalone Circom 2.x template (signals, arrays, simple loops, ``<==``, ``===``, ``<--``)."""
    clean = _strip_comments(source)
    tm = re.search(r"\btemplate\s+([A-Za-z_]\w*)\s*\(([^)]*)\)\s*\{", clean)
    if not tm:
        raise ValueError("No Circom `template Name(...) { ... }` block found.")
    tname = tm.group(1)
    param_names = [p.strip() for p in tm.group(2).split(",") if p.strip()]
    if len(param_names) != len(template_args):
        raise ValueError(
            f"Template `{tname}` expects {len(param_names)} parameter(s) {param_names}, got {len(template_args)}."
        )
    env_vars: dict[str, int] = dict(zip(param_names, [int(a) for a in template_args]))

    # Extract balanced template body
    depth = 0
    start = tm.end() - 1
    end = start
    for i in range(start, len(clean)):
        if clean[i] == "{":
            depth += 1
        elif clean[i] == "}":
            depth -= 1
            if depth == 0:
                end = i
                break
    body = clean[start + 1 : end]

    builder = CircuitBuilder(tname, field_prime=field_prime)
    p = field_prime

    def _eval_int_expr(expr_s: str, local_vars: dict[str, int]) -> int:
        """Safe deterministic AST evaluator for Circom loop bounds & array dimensions."""
        try:
            tree = ast.parse(expr_s.strip(), mode="eval")
        except SyntaxError as exc:
            raise ValueError(f"Invalid integer expression {expr_s!r}: {exc}") from exc

        def _walk(node: ast.AST) -> int:
            if isinstance(node, ast.Expression):
                return _walk(node.body)
            if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
                return int(node.value)
            if isinstance(node, ast.Name):
                if node.id not in local_vars:
                    raise ValueError(f"Unknown integer variable {node.id!r} in {expr_s!r}")
                return int(local_vars[node.id])
            if isinstance(node, ast.UnaryOp):
                val = _walk(node.operand)
                if isinstance(node.op, ast.UAdd):
                    return +val
                if isinstance(node.op, ast.USub):
                    return -val
                if isinstance(node.op, ast.Invert):
                    return ~val
                raise ValueError(f"Unsupported unary operator in {expr_s!r}")
            if isinstance(node, ast.BinOp):
                if isinstance(node.op, ast.Pow):
                    raise ValueError(f"Exponentiation `**` is disallowed in {expr_s!r}")
                left = _walk(node.left)
                right = _walk(node.right)
                if isinstance(node.op, ast.Add):
                    return left + right
                if isinstance(node.op, ast.Sub):
                    return left - right
                if isinstance(node.op, ast.Mult):
                    return left * right
                if isinstance(node.op, (ast.FloorDiv, ast.Div)):
                    if right == 0:
                        raise ValueError(f"Division by zero in {expr_s!r}")
                    return left // right
                if isinstance(node.op, ast.Mod):
                    if right == 0:
                        raise ValueError(f"Modulo by zero in {expr_s!r}")
                    return left % right
                if isinstance(node.op, ast.LShift):
                    if right < 0 or right > 512:
                        raise ValueError(f"Bit-shift out of safe bounds [0, 512] in {expr_s!r}")
                    return left << right
                if isinstance(node.op, ast.RShift):
                    if right < 0:
                        raise ValueError(f"Negative right-shift in {expr_s!r}")
                    return left >> right
                if isinstance(node.op, ast.BitOr):
                    return left | right
                if isinstance(node.op, ast.BitAnd):
                    return left & right
                if isinstance(node.op, ast.BitXor):
                    return left ^ right
                raise ValueError(f"Unsupported binary operator in {expr_s!r}")
            raise ValueError(f"Unsupported AST node {type(node).__name__} in {expr_s!r}")

        return _walk(tree)

    def _resolve_sig(tok: str, local_vars: dict[str, int]) -> int:
        if "[" in tok:
            base, idx_raw = tok.split("[", 1)
            idx_val = _eval_int_expr(idx_raw.rstrip("]"), local_vars)
            return builder._name_to_id[f"{base}[{idx_val}]"]
        return builder._name_to_id[tok]

    def _parse_poly(expr_s: str, local_vars: dict[str, int]) -> _PolyExpr:
        toks = [m.group(1) or m.group(2) or m.group(3) for m in _TOKEN_RE.finditer(expr_s)]
        pos = 0

        def _peek() -> str | None:
            return toks[pos] if pos < len(toks) else None

        def _consume() -> str:
            nonlocal pos
            t = toks[pos]
            pos += 1
            return t

        def _parse_expr() -> _PolyExpr:
            left = _parse_term()
            while _peek() in ("+", "-"):
                op = _consume()
                right = _parse_term()
                left = _poly_add(left, right, p, sign=1 if op == "+" else -1)
            return left

        def _parse_term() -> _PolyExpr:
            left = _parse_unary()
            while _peek() == "*":
                _consume()
                right = _parse_unary()
                left = _poly_mul(left, right, p)
            return left

        def _parse_unary() -> _PolyExpr:
            if _peek() == "-":
                _consume()
                sub = _parse_unary()
                return _poly_add(_PolyExpr(), sub, p, sign=-1)
            if _peek() == "+":
                _consume()
                return _parse_unary()
            return _parse_atom()

        def _parse_atom() -> _PolyExpr:
            t = _peek()
            if t is None:
                raise ValueError(f"Unexpected end of expression: {expr_s!r}")
            if t == "(":
                _consume()
                val = _parse_expr()
                if _peek() != ")":
                    raise ValueError(f"Unclosed parenthesis in expression: {expr_s!r}")
                _consume()
                return val
            _consume()
            if re.fullmatch(r"0x[0-9a-fA-F]+|\d+", t):
                return _PolyExpr(lin={0: int(t, 0) % p})
            if t in local_vars:
                return _PolyExpr(lin={0: int(local_vars[t]) % p})
            if "[" in t or t in builder._name_to_id:
                sid = _resolve_sig(t, local_vars)
                return _PolyExpr(lin={sid: 1})
            raise ValueError(f"Unknown identifier {t!r} in Circom expression {expr_s!r}")

        return _parse_expr()

    def _emit_poly_eq(lhs_s: str, rhs_s: str, local_vars: dict[str, int], raw_stmt: str) -> None:
        # Handle explicit single product `(A) * (B) === C` cleanly as one R1CS constraint
        if "*" in lhs_s and not any(op in rhs_s for op in ("*",)):
            # Split top-level product if exact binary product
            lp = _parse_poly(lhs_s, local_vars)
            rp = _parse_poly(rhs_s, local_vars)
            if lp.is_linear() and rp.is_linear():
                builder.add_linear_eq(lp.lin, rp.lin, source=raw_stmt)
                return
            # Try splitting lhs_s at top-level '*'
            depth_p = 0
            mul_positions: list[int] = []
            for idx_c, ch in enumerate(lhs_s):
                if ch == "(":
                    depth_p += 1
                elif ch == ")":
                    depth_p -= 1
                elif ch == "*" and depth_p == 0:
                    mul_positions.append(idx_c)
            if len(mul_positions) == 1:
                mpos = mul_positions[0]
                a_p = _parse_poly(lhs_s[:mpos], local_vars)
                b_p = _parse_poly(lhs_s[mpos + 1 :], local_vars)
                if a_p.is_linear() and b_p.is_linear() and rp.is_linear():
                    builder.add_constraint(a_p.lin, b_p.lin, rp.lin, source=raw_stmt)
                    return

        diff = _poly_add(_parse_poly(lhs_s, local_vars), _parse_poly(rhs_s, local_vars), p, sign=-1)
        if diff.is_linear():
            builder.add_linear_eq(diff.lin, {}, source=raw_stmt)
            return
        if len(diff.quad) == 1:
            ((i, j), coeff) = next(iter(diff.quad.items()))
            neg_lin = {k: (-v) % p for k, v in diff.lin.items()}
            builder.add_constraint({i: coeff}, {j: 1}, neg_lin, source=raw_stmt)
            return
        raise ValueError(f"Unsupported multi-product polynomial constraint in subset parser: {raw_stmt!r}")

    def _exec_block(blk: str, local_vars: dict[str, int]) -> None:
        i = 0
        n = len(blk)
        while i < n:
            while i < n and blk[i].isspace():
                i += 1
            if i >= n:
                break
            # Simple `for (var k = start; k < end; k++) { ... }`
            fm = re.match(
                r"for\s*\(\s*var\s+([A-Za-z_]\w*)\s*=\s*([^;]+);\s*\1\s*(<|<=)\s*([^;]+);\s*\1(?:\+\+|\s*\+=\s*1)\s*\)\s*\{",
                blk[i:],
            )
            if fm:
                vname = fm.group(1)
                start_v = _eval_int_expr(fm.group(2), local_vars)
                op = fm.group(3)
                end_v = _eval_int_expr(fm.group(4), local_vars)
                open_b = i + fm.end() - 1
                d = 0
                close_b = open_b
                for j in range(open_b, n):
                    if blk[j] == "{":
                        d += 1
                    elif blk[j] == "}":
                        d -= 1
                        if d == 0:
                            close_b = j
                            break
                inner = blk[open_b + 1 : close_b]
                stop = end_v + 1 if op == "<=" else end_v
                for kv in range(start_v, stop):
                    local_vars[vname] = kv
                    _exec_block(inner, local_vars)
                i = close_b + 1
                continue

            semi = blk.find(";", i)
            if semi < 0:
                break
            stmt = blk[i:semi].strip()
            i = semi + 1
            if not stmt or stmt.startswith("assert(") or stmt.startswith("assert "):
                continue

            # Signal declaration
            sm = re.match(r"signal\s+(?:(input|output)\s+)?([A-Za-z_]\w*)(?:\[([^\]]+)\])?$", stmt)
            if sm:
                kind_s, sname, arr_s = sm.group(1), sm.group(2), sm.group(3)
                add_fn = (
                    builder.add_input
                    if kind_s == "input"
                    else (builder.add_output if kind_s == "output" else builder.add_intermediate)
                )
                if arr_s:
                    alen = _eval_int_expr(arr_s, local_vars)
                    for idx_a in range(alen):
                        add_fn(f"{sname}[{idx_a}]")
                else:
                    add_fn(sname)
                continue

            # Scalar var declaration / update (e.g. `var lc1 = 0;`, `var e2 = 1;`, `e2 = e2 + e2;`)
            vm = re.match(r"(?:var\s+)?([A-Za-z_]\w*)\s*=\s*(.+)$", stmt)
            if vm and vm.group(1) not in builder._name_to_id and "<==" not in stmt and "===" not in stmt and "<--" not in stmt:
                vname, expr_rhs = vm.group(1), vm.group(2).strip()
                if expr_rhs == "0" and vname not in local_vars:
                    local_vars[vname] = 0
                else:
                    local_vars[vname] = _eval_int_expr(expr_rhs, local_vars)
                continue

            if "<==" in stmt:
                lhs, rhs = stmt.split("<==", 1)
                _emit_poly_eq(lhs.strip(), rhs.strip(), local_vars, stmt)
            elif "===" in stmt:
                lhs, rhs = stmt.split("===", 1)
                _emit_poly_eq(lhs.strip(), rhs.strip(), local_vars, stmt)
            elif "<--" in stmt:
                lhs, _rhs = stmt.split("<--", 1)
                sid = _resolve_sig(lhs.strip(), local_vars)
                builder.mark_arrow_assignment(sid)

    _exec_block(body, dict(env_vars))
    ir = builder.build()
    ir.metadata["source_format"] = "circom_subset"
    return ir


def load_circuit(
    target_path: str | Path,
    *,
    sym_path: str | Path | None = None,
    include_dirs: Sequence[str | Path] = (),
    opt_level: str = "O1",
    circom_bin: str | None = None,
    template_args: Sequence[int] = (),
    field_prime: int = BN254_SCALAR_FIELD,
) -> CircuitIR:
    """Unified loader accepting ``.r1cs`` binary, snarkjs ``.json``, or ``.circom`` source."""
    p = Path(target_path).expanduser().resolve()
    if not p.is_file():
        raise FileNotFoundError(f"Target file not found: {p}")

    suffix = p.suffix.lower()
    if suffix == ".r1cs":
        return load_r1cs_binary(p, sym_path=sym_path)
    if suffix == ".json":
        return load_snarkjs_r1cs_json(p, sym_content=Path(sym_path) if sym_path else None)
    if suffix == ".circom":
        from unsat_zk.scanner import detect_custom_templates_in_file

        custom_files = detect_custom_templates_in_file(p, include_dirs=include_dirs)
        if custom_files:
            return _build_custom_templates_stub_ir(p.stem, p, custom_files, field_prime=field_prime)
        src = p.read_text(encoding="utf-8", errors="ignore")
        has_main = bool(re.search(r"\bcomponent\s+main\b", _strip_comments(src)))
        if has_main and resolve_circom_binary(circom_bin) is not None:
            return compile_circom_to_ir(
                p,
                include_dirs=include_dirs,
                opt_level=opt_level,
                circom_bin=circom_bin,
            )
        return parse_circom_subset(src, template_args=template_args, field_prime=field_prime)
    raise ValueError(f"Unsupported circuit file extension {suffix!r} (expected .r1cs, .json, or .circom)")

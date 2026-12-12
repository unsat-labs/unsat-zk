"""Pure-Python Circom ``.sym`` symbol table parser.

Parses standard ``circom --sym`` CSV lines::

    <label_id>,<witness_wire_id>,<component_id>,<signal_name>

Handles Circom ``--O1`` / ``--O2`` optimized symbol files where eliminated wires
carry ``witness_wire_id == -1`` and where multiple hierarchical signal aliases
share a single witness wire index.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path


@dataclass(frozen=True)
class SymEntry:
    """One parsed row from a Circom ``.sym`` file."""

    label_id: int
    wire_id: int  # -1 when eliminated by circom --O1/--O2
    component_id: int
    signal_name: str


@dataclass
class SymTable:
    """Indexed view of a Circom ``.sym`` signal hierarchy."""

    entries: list[SymEntry] = field(default_factory=list)
    primary_by_wire: dict[int, str] = field(default_factory=dict)
    aliases_by_wire: dict[int, list[str]] = field(default_factory=dict)
    name_by_label: dict[int, str] = field(default_factory=dict)
    eliminated_signals: list[str] = field(default_factory=list)
    eliminated_main_signals: list[str] = field(default_factory=list)

    @property
    def has_eliminated_main_io(self) -> bool:
        """True when top-level ``main.<signal>`` wire(s) were eliminated (``wire_id == -1``)."""
        return len(self.eliminated_main_signals) > 0

    def resolve_wire(self, wire_id: int, default: str) -> str:
        """Return the preferred human-readable signal name for ``wire_id``."""
        return self.primary_by_wire.get(wire_id, default)

    def all_wire_aliases(self, wire_id: int) -> list[str]:
        """Return every symbol alias mapped to ``wire_id``."""
        return list(self.aliases_by_wire.get(wire_id, ()))


def _is_top_level_main_signal(sig_name: str) -> bool:
    """Return True for direct top-level ``main.<name>`` signals (excluding subcomponent signals)."""
    return sig_name.startswith("main.") and "." not in sig_name[5:]


def parse_sym_text(sym_text: str) -> SymTable:
    """Parse raw Circom ``.sym`` text into a ``SymTable``."""
    table = SymTable()
    for raw_line in sym_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split(",", 3)
        if len(parts) < 4:
            continue
        try:
            label_id = int(parts[0].strip())
            wire_id = int(parts[1].strip())
            comp_id = int(parts[2].strip())
        except ValueError:
            continue
        sig_name = parts[3].strip()
        if not sig_name:
            continue

        entry = SymEntry(
            label_id=label_id,
            wire_id=wire_id,
            component_id=comp_id,
            signal_name=sig_name,
        )
        table.entries.append(entry)
        if label_id >= 0:
            table.name_by_label.setdefault(label_id, sig_name)

        if wire_id < 0:
            table.eliminated_signals.append(sig_name)
            if _is_top_level_main_signal(sig_name):
                table.eliminated_main_signals.append(sig_name)
            continue
        if wire_id == 0:
            continue

        aliases = table.aliases_by_wire.setdefault(wire_id, [])
        if sig_name not in aliases:
            aliases.append(sig_name)

        # Prefer shortest top-level `main.*` alias as primary display name
        cur = table.primary_by_wire.get(wire_id)
        if cur is None or len(sig_name) < len(cur):
            table.primary_by_wire[wire_id] = sig_name

    return table


def load_sym_file(path: str | Path) -> SymTable:
    """Load and parse a Circom ``.sym`` file from disk."""
    p = Path(path).expanduser().resolve()
    return parse_sym_text(p.read_text(encoding="utf-8", errors="ignore"))

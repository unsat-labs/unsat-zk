# Unsat (`unsat-zk`)

**Z3 Formal Verification Engine for Circom & R1CS Zero-Knowledge Circuits**

[![CI](https://github.com/unsat-labs/unsat-zk/actions/workflows/ci.yml/badge.svg)](https://github.com/unsat-labs/unsat-zk/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](https://www.python.org/)
[![SARIF 2.1.0](https://img.shields.io/badge/SARIF-2.1.0-brightgreen.svg)](https://sarifweb.azurewebsites.net/)

`Unsat` is a lightweight, zero-Node.js, MIT-licensed formal verification CLI that proves witness determinism, detects BN254/prime-field aliasing, and verifies comparator domain bounds directly over compiled **iden3 binary `.r1cs`** and **`.sym`** artifacts using **Z3 SMT** + **independent Python `mod p` witness verification**.

---

## Why Syntactic Circom Linters Are Not Enough

Pattern-based Circom linters operate on source syntax and routinely miss (or falsely flag) real-world cryptographic soundness bugs:

1. **Field Aliasing (`x` vs. `x + p < 2^254`):**
   `Num2Bits(254)` over BN254 has zero missing `<--` / `===` constraints — every bit is boolean-constrained and sums to `in (mod p)`. Yet because $2^{254} > p_{\text{BN254}}$, every input $x \in [0, 2^{254} - p)$ admits **two distinct valid binary witnesses** ($x$ and $x + p$). `Unsat` models the exact prime-field R1CS in Z3 and synthesizes a concrete, independently verified `mod p` witness pair proving the aliasing bug (`VULNERABLE_ALIASING`), while proving `Num2Bits(253)` or `Num2Bits_strict` formally `UNSAT` (`PROVEN_STRONG_UNIQUE`).
2. **Post-`--O1` Unguarded Comparators (`LessThan`, `GreaterThan`, `LessEqThan`, `GreaterEqThan`):**
   When compiled with `circom --O1` or `--O2`, linear signal aliases like `lt.in[0]`, `lt.in[1]`, and `lt.n2b.in` are eliminated (assigned wire `-1` in `.sym`). `Unsat` reconstructs comparator semantics directly from R1CS linear equations and queries Z3 over the **entire circuit** to determine whether upstream `Num2Bits(n)` range checks (even across separate templates or components) eliminate field wrap-around (`UNSAT`, **0% false positives** on guarded circuits; concrete `mod p` counterexample on unguarded circuits).
3. **Zero False-Confidence Witness Verification:**
   Every Z3 `SAT` counterexample is independently re-evaluated in exact Python integer arithmetic modulo `p` (`verify_r1cs_witness_mod_p`) before being emitted.

---

## Installation

```bash
git clone https://github.com/unsat-labs/unsat-zk.git
cd unsat-zk
pip install -e ".[dev]"
```

Pure Python + `z3-solver` — no Node.js or `snarkjs` required to parse binary `.r1cs` / `.sym` files. If `circom` is available on `PATH` (or via `UNSAT_CIRCOM_BIN`), `unsat verify` can also compile `.circom` sources directly with `--O0` / `--O1` / `--O2`.

---

## Quickstart CLI

### 1. Formally Verify a Compiled `.r1cs` (Auto-Loads Sibling `.sym`)

```bash
# Detect BN254 Num2Bits(254) field aliasing (returns exit code 1 with --fail-on-findings)
unsat verify tests/fixtures/num2bits_254_aliasing.r1cs --fail-on-findings

# Prove guarded LessThan(32) compiled under circom --O1 is sound (exit code 0)
unsat verify tests/fixtures/guarded_lessthan32_O1.r1cs --fail-on-findings

# Verify a .circom file directly and emit GitHub Code Scanning SARIF 2.1.0
unsat verify path/to/circuit.circom -l node_modules --format sarif --out unsat.sarif --fail-on-findings
```

### 2. Fast Static Pre-Scan Across a Circom Repository

```bash
unsat scan circuits/ --format text
unsat scan circuits/ --format sarif --out unsat-scan.sarif --fail-on-findings
```

### 3. Run Reproducible Built-In Benchmarks

```bash
unsat benchmark
```

Example output (real binary `.r1cs` + `.sym` round-trip over 254-bit BN254):

| Benchmark | Constraints | Verdict | Z3 Proof / Witness |
|---|---:|---|---|
| BN254 `Num2Bits(254)` Aliasing | 255 | `VULNERABLE_ALIASING` | `SAT` (independently verified mod `p`) |
| BN254 `Num2Bits(253)` Sound | 254 | `PROVEN_STRONG_UNIQUE` | `UNSAT` (proven) |
| Unguarded `LessThan(32)` Wrap-Around | 38 | `VULNERABLE_UNBOUNDED_COMPARATOR` | `SAT` (independently verified mod `p`) |
| Guarded `LessThan(32)` (`--O1`) Sound | 101 | `PROVEN_STRONG_UNIQUE` | `UNSAT` (proven, 0 FPs) |
| Under-Constrained Quadratic Output | 2 | `VULNERABLE_NONDETERMINISTIC` | `SAT` (independently verified mod `p`) |
| Constrained Quadratic Product | 1 | `PROVEN_STRONG_UNIQUE` | `UNSAT` (proven) |

### Real-World Scale & Multi-Field Verification

Evaluated offline against real open-source Circom libraries (`lurk-lab/keccak-circom-gadget`, `0xPolygon/pil-stark`, and `iden3/circomlib`) across both **BN254** (254-bit prime) and **Goldilocks** ($p = 2^{64} - 2^{32} + 1$, 64-bit prime) fields:

| Open-Source Circuit / Primitive | Field Prime | R1CS Constraints | Signals | Verdict | Time |
|---|---|---:|---:|---|---:|
| `lurk-lab/keccak-circom-gadget` (`Keccak(256, 256)`, 24 rounds) | BN254 (254-bit) | 239,176 | 239,433 | `PROVEN_STRONG_UNIQUE` | ~37.3s |
| `0xPolygon/pil-stark` (`circuits.bn128/LinearHash(4)`) | BN254 (254-bit) | 1,896 | 1,924 | `PROVEN_STRONG_UNIQUE` | 0.59s |
| `0xPolygon/pil-stark` (`circuits.gl/AliasCheck()`) | Goldilocks (64-bit) | 97 | 161 | `PROVEN_STRONG_UNIQUE` | 0.09s |
| `0xPolygon/pil-stark` (`circuits.gl/Bits2Num_strict()`) | Goldilocks (64-bit) | 98 | 162 | `PROVEN_STRONG_UNIQUE` | 0.07s |
| `0xPolygon/pil-stark` (`circuits.gl/Num2Bits(64)`) | Goldilocks (64-bit) | 65 | 66 | `VULNERABLE_ALIASING` (`0 ≡ p` mod $p$, verified) | 0.11s |
| `iden3/circomlib` (`AliasCheck`, `--O1` bit-gap) | BN254 (254-bit) | 135 | 136 | `PROVEN_STRONG_UNIQUE` | < 0.15s |

> **Reproducibility & Scalability Note:** Reproduce any entry above by compiling the public circuit with `circom <circuit>.circom --r1cs --sym --O1` and running `unsat verify <circuit>.r1cs --sym <circuit>.sym --fail-on-findings`. On large deterministic hash circuits such as 24-round `Keccak(256, 256)` (`239,176` constraints), `unsat-zk`'s Picus-style static uniqueness fixpoint discharges deterministic boolean XOR/AND/shift wires directly over the R1CS constraint graph before invoking Z3 twin-witness SMT solving, keeping verification times in tens of seconds on standard CPU hardware.

`unsat-zk v0.1.1` also handles two real-world Circom compiler edge cases with **0% false positives**:
- **`--O1` Linear Pass-Through Wire Elimination:** Automatically detects eliminated top-level `main.*` I/O wires (`witness_idx == -1` in `.sym`) and transparently recompiles `.circom` sources with `--O0` (or emits `INCONCLUSIVE_O1_WIRE_ELIMINATED` on pre-compiled `.r1cs` binaries with a `--O0` hint).
- **Circom 2.1+ Custom Plonkish Gates (`pragma custom_templates;`):** Cleanly skips non-R1CS custom-gate templates (`SKIPPED_CUSTOM_GATES_NON_R1CS`) in both `unsat scan` and `unsat verify`.

---

## GitHub Actions & Code Scanning (SARIF 2.1.0)

Upload `Unsat` findings directly into GitHub Security Alerts:

```yaml
- name: Verify R1CS circuits with Unsat
  run: |
    pip install unsat-zk
    unsat verify build/circuit.r1cs --sym build/circuit.sym --format sarif --out unsat.sarif --fail-on-findings

- name: Upload SARIF to GitHub Code Scanning
  if: always()
  uses: github/codeql-action/upload-sarif@v3
  with:
    sarif_file: unsat.sarif
```

---

## Architecture

- `unsat_zk.r1cs` — Pure-Python iden3 binary `.r1cs` v1 parser & writer, snarkjs JSON loader, Circom subset parser, and optional `circom` compiler driver.
- `unsat_zk.sym_parser` — Circom `.sym` signal hierarchy & alias mapper (handling `--O1`/`--O2` eliminated wires).
- `unsat_zk.prover` — Prime-field Z3 backend (`BN254`, `BLS12-381`, arbitrary prime `p`), Picus-style sound static uniqueness propagation, and twin-witness determinism/aliasing prover with independent Python `mod p` verification.
- `unsat_zk.comparators` — Pure R1CS-Z3 semantic comparator domain-overflow prover with linear-relaxation fast-path (`QF_LIA`) and sound bit-packing upper bounds.
- `unsat_zk.scanner` — Fast Circom source-level static risk pre-scanner.
- `unsat_zk.sarif` — Valid SARIF 2.1.0, JSON, and terminal formatters.

---

## Companion Portfolio & Grant Documentation

- **EVM Formal Verification Portfolio (28 Z3 `UNSAT` proofs across 1inch SwapVM, Alchemix v3, and Lido Lend):** [unsat-labs/evm-formal-verification-portfolio](https://github.com/unsat-labs/evm-formal-verification-portfolio)
- **Grant Proposals:** [docs/THEDAO_SECURITY_FUND_PROPOSAL.md](docs/THEDAO_SECURITY_FUND_PROPOSAL.md) · [docs/GRANT_PROPOSAL_ESP_ZK.md](docs/GRANT_PROPOSAL_ESP_ZK.md)

---

## Contact & Security Disclosure

For formal verification inquiries, ecosystem grant collaboration, or responsible security disclosure of issues found in `unsat-zk`, contact **[unsat.labs@proton.me](mailto:unsat.labs@proton.me)** or open an issue on [GitHub](https://github.com/unsat-labs/unsat-zk/issues).

---

## License

MIT License — see [LICENSE](LICENSE).

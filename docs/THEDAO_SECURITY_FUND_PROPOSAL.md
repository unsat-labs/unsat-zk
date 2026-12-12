# Grant Application: `unsat-zk` — Automated Formal Verification for Ethereum Hash-Based & Arithmetic ZK Circuits

- **Target Track:** TheDAO Security Fund — Round 2 (**ETHSecurity Initiatives**, deadline January 31, 2027) & Ethereum Foundation **ESP Office Hours**
- **Project:** [`unsat-labs/unsat-zk`](https://github.com/unsat-labs/unsat-zk) (`v0.1.1` already shipped, 100% MIT-licensed open-source public good)
- **Companion Track Record:** [`unsat-labs/evm-formal-verification-portfolio`](https://github.com/unsat-labs/evm-formal-verification-portfolio) (28 standalone `100% UNSAT` Z3 SMT proofs across production Ethereum contracts: `1inch/swap-vm`, `alchemix-finance/v3`, and `lidofinance/lend-markets`, continuously verified in GitHub Actions)
- **Requested Funding:** **$21,000 USD** across 3 outcome-gated milestones (**38.1% / $8,000 allocated to the Milestone 3 Ecosystem Adoption Gate**, exceeding TheDAO Security Fund's `>= 1/3` adoption requirement)
- **Contact:** `unsat.labs@proton.me`

---

## 1. Executive Summary & Alignment with Ethereum Security Priorities

Under-constrained arithmetic circuits remain the highest-severity, hardest-to-detect failure mode across Ethereum ZK rollups, bridges, identity protocols, and hash-based STARK/SNARK gadgets. A single missing range guard or prime-field aliasing edge passes 100% of honest-prover unit tests while allowing unsound proof forgery.

As Ethereum accelerates toward **post-BN254 hash-based ZK systems** (Keccak-256 gadgets, 64-bit Goldilocks / Plonky / STARK fields, and Noir/ACIR rollups), teams lack a lightweight, zero-Node.js, CI-native formal verifier that proves circuit determinism directly over compiled prime-field constraint systems.

**`unsat-zk v0.1.1` is already working open-source software** (`Python 3.10+` + `z3-solver` only, MIT license) that parses native binary `.r1cs` (iden3 v1) and `.sym` files and proves witness uniqueness, prime-field aliasing safety, and post-`--O1` comparator domain bounds in Z3, outputting native **GitHub Code Scanning SARIF 2.1.0**.

### How `unsat-zk` Compares to Existing Circom Verification Tooling

| Capability | Syntactic Linters (`circomspect`) | Academic Uniqueness Solvers (`Picus` / `Ecne`) | `unsat-zk` (`v0.1.1`) |
|---|---|---|---|
| **Runtime & CI Footprint** | Rust CLI (source AST heuristics only; no SMT proof) | Heavy Racket / Rosette / Docker or custom SMT toolchain | Lightweight `pip install` pure-Python + `z3-solver` (zero Node.js) |
| **Post-`--O1` Comparator Domain Proving** | Heuristic warning only (high FP/FN across components) | Uniqueness-only (misses deterministic `LessThan`/`GreaterThan` wrap-around) | Semantic R1CS-Z3 domain-overflow prover, even on deterministic `--O1` circuits (`0%` FP on guarded comparators) |
| **Multi-Field & `--O1` Wire Handling** | Source-level only (no compiled `.r1cs` prime semantics) | Primarily BN254 R1CS; sensitive to `--O1` eliminated wires | Native **BN254 + 64-bit Goldilocks** support & automatic `--O1` wire-elimination fallback (`--O0` recompile / explicit inconclusive) |
| **CI Alerts & Counterexample Verification** | Terminal / SARIF syntactic warnings (no witness) | Research logs (no native GitHub Code Scanning SARIF) | Native **GitHub Code Scanning SARIF 2.1.0** + independent pure-Python `mod p` verification on every counterexample |

---

## 2. Proven Engineering Track Record (Already Shipped Before Requesting Funding)

### A. `unsat-zk v0.1.1` Multi-Field & Real-Scale Benchmarks

Evaluated offline on real open-source ZK libraries across both **BN254** (254-bit prime) and **Goldilocks** ($p = 2^{64} - 2^{32} + 1$, 64-bit STARK prime) with independent pure-Python `mod p` verification on every counterexample:

| Open-Source Circuit / Library | Prime Field | Constraints | Signals | Formal Verdict | Solve Time |
|---|---|---:|---:|---|---:|
| `lurk-lab/keccak-circom-gadget` (`Keccak(256, 256)`, 24 rounds) | BN254 (254-bit) | **239,176** | 239,433 | `PROVEN_STRONG_UNIQUE` | **~37.3s** |
| `0xPolygon/pil-stark` (`circuits.bn128/LinearHash(4)`) | BN254 (254-bit) | 1,896 | 1,924 | `PROVEN_STRONG_UNIQUE` | 0.59s |
| `0xPolygon/pil-stark` (`circuits.gl/AliasCheck()`) | Goldilocks (64-bit) | 97 | 161 | `PROVEN_STRONG_UNIQUE` | 0.09s |
| `0xPolygon/pil-stark` (`circuits.gl/Bits2Num_strict()`) | Goldilocks (64-bit) | 98 | 162 | `PROVEN_STRONG_UNIQUE` | 0.07s |
| `0xPolygon/pil-stark` (`circuits.gl/Num2Bits(64)`) | Goldilocks (64-bit) | 65 | 66 | `VULNERABLE_ALIASING` (mod-$p$ verified) | 0.11s |
| `iden3/circomlib` (`AliasCheck`, `--O1` bit-gap) | BN254 (254-bit) | 135 | 136 | `PROVEN_STRONG_UNIQUE` | < 0.15s |

> **Reproducibility & Scalability Note:** Reproduce any row above by compiling the public `.circom` circuit (`circom <circuit>.circom --r1cs --sym --O1`) and running `unsat verify <circuit>.r1cs --sym <circuit>.sym --fail-on-findings`. On large deterministic hash gadgets like 24-round `Keccak(256, 256)` (`239,176` constraints), Picus-style static uniqueness fixpoint propagation discharges deterministic boolean XOR/AND/shift wires directly over the R1CS graph before Z3 twin-witness SMT solving is invoked.

Key `v0.1.1` compiler hardening already shipped:
- **Post-`--O1` Comparator Domain Prover:** Infers `LessThan`/`GreaterThan` bounds directly from R1CS linear equations even after `circom --O1` strips sub-component wire names (`0%` false positives on guarded comparators).
- **Automatic `--O1` Wire-Elimination Fallback:** Detects `witness_idx == -1` on top-level `main.*` I/O wires and transparently recompiles `.circom` sources with `--O0` (or reports `INCONCLUSIVE_O1_WIRE_ELIMINATED` on prebuilt binaries).
- **Custom Plonkish Gate Detection:** Cleanly detects Circom 2.1+ `pragma custom_templates;` files (`SKIPPED_CUSTOM_GATES_NON_R1CS`) rather than emitting false positives.
- **Native GitHub Security Integration:** Emits valid **SARIF 2.1.0** (`unsat verify --format sarif --fail-on-findings`).

### B. Companion Production EVM Formal Verification Portfolio
To demonstrate broader Ethereum formal verification discipline, our companion MIT repository **[`unsat-labs/evm-formal-verification-portfolio`](https://github.com/unsat-labs/evm-formal-verification-portfolio)** ships **28 standalone, CI-verified `100% UNSAT` Z3 SMT proofs** covering fixed-point math, ERC-7201 storage namespaces, virtual-share ERC-4626 rounding, inductive registry bijections, and trailing-anchor oracle bounds across production open-source Ethereum repositories:
- **`1inch/swap-vm`** (`6cbbfccd`): 12/12 `UNSAT` theorems (`FeeProtocol`, `ProtocolFee`, `NativeOrderEscrow`, `VM`, `Extruction`, `StorageSlots`, `Invalidators`, `Decay`).
- **`alchemix-finance/v3`** (`3e8abe6`): 6/6 `UNSAT` theorems (`FluidLiteETHStrategy`, `SFraxETHStrategy`, `EtherfiEETHStrategy`, `MorphoBlueMarketStrategy`, `AlchemistV3`).
- **`lidofinance/lend-markets`** (`cfc464c`): 10/10 `UNSAT` theorems (`LidoLendERC4626`, `LidoLendVaultAdapter`, `ExitBookLib`, `CircuitBreaker/Registry`, `WstEthRateOracle`, `TrailingAnchorOracleBase`).

---

## 3. Lean 3-Milestone Scope & Budget ($21,000 Total)

**Upfront In-Kind Co-Funding:** The complete `v0.1.0–v0.1.1` core binary `.r1cs`/`.sym` engine, Picus-style static uniqueness propagator, multi-field Z3 backend (BN254 + Goldilocks), SARIF 2.1.0 emitter, and companion 28-theorem EVM verification portfolio were built and shipped **100% self-funded** prior to this application. We also welcome partial ecosystem co-funding (e.g., joint milestone support alongside EF ESP or L2 ZK ecosystem programs).

Designed for strict capital efficiency and full compliance with TheDAO Security Fund's **`>= 1/3` Adoption Milestone** requirement:

| Milestone | Timeline | Budget (USD) | Share of Grant | Primary Outcome |
|---|---:|---:|---:|---|
| **M1: Modular R1CS Slicing & Noir ACIR / Plonkish Bridge** | Weeks 1–6 | **$7,000** | 33.3% | Scale verification to multi-gadget rollup circuits & add experimental Noir ACIR support |
| **M2: `unsat-labs/unsat-action` GitHub CI & `snarkjs` Witness Exporter** | Weeks 7–10 | **$6,000** | 28.6% | Zero-config PR gating in GitHub Marketplace + verifiable `.wtns` / `input.json` counterexample exports |
| **M3: Ecosystem Adoption Gate (`>= 15` Open-Source Ethereum ZK Repos)** | Weeks 11–16 | **$8,000** | **38.1%** (`> 1/3`) | Verifiable reports, `>= 5` opt-in CI integrations, `v1.0.0` PyPI release & zero-FP audit |
| **Total** | **16 Weeks** | **$21,000** | **100.0%** | **Permanent MIT Public Good** |

### Milestone 1 — Modular R1CS Slicing & Noir ACIR / Plonkish Bridge ($7,000 | Weeks 1–6)
- **Deliverables:**
  1. **Component-Level Assume-Guarantee Slicing:** Partition large `.r1cs` graphs (`10k–500k+` constraints) along `.sym` component boundaries, substituting already-proven deterministic hash gadgets (Keccak, Poseidon, MiMC) with sound uninterpreted function summaries while preserving exact range/comparator arithmetic.
  2. **Expanded Prime-Field Support:** Native first-class presets for `BN254`, `BLS12-381`, `Goldilocks`, `BabyBear`, and `KoalaBear` (aligning with Ethereum hash-based STARK/zkVM migration).
  3. **Noir ACIR / Plonkish Frontend Adapter (Experimental):** Translate Noir ACIR arithmetic/range gates into `unsat-zk`'s `CircuitIR` so Noir teams share the same Z3 uniqueness and aliasing backend.
- **Objective Acceptance Criteria:**
  - Sub-10s modular verification on real-world Merkle inclusion and hash-based rollup gadgets (`>= 10,000` constraints).
  - `100%` passing automated CI matrix across Python `3.10–3.13` with `0%` false positives on canonical sound reference circuits.

### Milestone 2 — Turnkey `unsat-labs/unsat-action` GitHub Marketplace CI & `snarkjs` Counterexample Exporter ($6,000 | Weeks 7–10)
- **Deliverables:**
  1. **Official GitHub Action (`unsat-labs/unsat-action`):** One-line workflow supporting both raw `.circom` sources and pre-compiled `.r1cs`/`.sym` artifacts, uploading **SARIF 2.1.0** directly to GitHub Code Scanning and posting concise PR check summaries.
  2. **Inline Specification Annotations:** Non-invasive comment directives (`//@unsat-range`, `//@unsat-unique`, `//@unsat-assume`) that never interfere with `circom` compilation.
  3. **Reproducible `snarkjs` Counterexample Witness Exporter:** Export twin-witness under-constrained / field-aliasing counterexamples (where circuit inputs are identical) as iden3 binary **`.wtns` witness pairs (`witness_1.wtns`, `witness_2.wtns`)** directly verifiable via `snarkjs wtns check` alongside a structured JSON witness diff; for single-witness unbounded comparator wrap-around findings, export ready-to-replay **`input.json`** files.
- **Objective Acceptance Criteria:**
  - End-to-end `unsat-action` demo workflow completing in `< 60s` on `ubuntu-latest` runners with schema-validated SARIF 2.1.0 upload.
  - Automated round-trip tests proving exported binary `witness_1.wtns` / `witness_2.wtns` pairs pass `snarkjs wtns check` on identical inputs with divergent outputs or malleable internal wires, and exported comparator `input.json` files reproduce wrap-around witness execution cleanly.

### Milestone 3 (Adoption Gate — 38.1% of Budget) — Measurable Ecosystem Integration Across `>= 15` Open-Source Ethereum ZK Repositories ($8,000 | Weeks 11–16)
- **Deliverables:**
  1. **Open-Source Ethereum ZK Verification Corpus (`>= 15` Active Repos):** Run reproducible `unsat-zk` formal verification suites across at least **15 active open-source Ethereum ZK repositories** (covering `circomlib`, MACI, Semaphore, zkEmail, Polygon `pil-stark` primitives, Keccak/Poseidon/SHA-256 gadgets, ECDSA/EdDSA signature circuits, and open Noir circuits) under `--O0`, `--O1`, and `--O2`.
  2. **Opt-In Upstream CI Integration & Maintainer Adoption:** Deliver reproducible formal verification reports to target maintainers first, and open upstream GitHub Actions (`unsat-action`) integration PRs **strictly opt-in upon maintainer approval** (zero unsolicited PR spam; targeting **`>= 5` confirmed external integrations** across the `>= 15` verified ZK repositories).
  3. **`unsat-zk v1.0.0` PyPI Release & Auditor Handbook:** Stable versioned release on PyPI (`pip install unsat-zk`), complete CLI/API documentation, and a practical guide for ZK audit teams.
- **Objective Acceptance Criteria (Verifiable On-Chain / Public GitHub Evidence):**
  - Publicly reproducible benchmark & soundness report covering `>= 15` open-source Ethereum ZK repositories (`>= 40` real-world templates) with exact commit pins, timings, and `0%` false-positive rate on verified sound circuits.
  - Public tracker of maintainer-approved opt-in `unsat-action` CI integrations (`>= 5` confirmed external integrations) and verification reports.
  - Published MIT `unsat-zk v1.0.0` package on PyPI with green multi-OS CI.

---

## 4. Sustainability, Licensing & Security Disclosure Commitment

- **100% MIT Permissive License:** Every line of `unsat-zk`, `unsat-action`, benchmark fixtures, and documentation is permanently free and open-source under MIT (zero closed-core features, zero SaaS paywalls).
- **Responsible Disclosure:** If running the Milestone 3 ecosystem verification corpus uncovers any genuine under-constrained bug in an active protocol, it will be disclosed privately via the protocol's `SECURITY.md` / responsible disclosure channel — never published unpatched in the public corpus.
- **Long-Term Maintenance:** Lightweight pure-Python + `z3-solver` architecture keeps maintenance overhead minimal and self-sustainable alongside independent formal verification work.

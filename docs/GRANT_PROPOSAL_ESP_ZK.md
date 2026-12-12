# Grant Proposal: `Unsat` (`unsat-zk`) — Open-Source Semantic R1CS/Circom Formal Verification Engine & CI Standard

- **Project Name:** Unsat (`unsat-zk`)
- **Repository:** [https://github.com/unsat-labs/unsat-zk](https://github.com/unsat-labs/unsat-zk)
- **Companion EVM Formal Verification Portfolio:** [https://github.com/unsat-labs/evm-formal-verification-portfolio](https://github.com/unsat-labs/evm-formal-verification-portfolio)
- **License:** MIT (100% Free & Open-Source Public Good)
- **Target Grant Programs:** Ethereum Foundation Ecosystem Support Program (ESP), Privacy & Scaling Explorations (PSE), Scroll / Aztec / Polygon ZK Ecosystem Grants
- **Requested Funding:** **$21,000 USD** across 3 outcome-gated milestones (**M1: $7,000** · **M2: $6,000** · **M3 Adoption Gate: $8,000 / 38.1%**)
- **Current Release Status:** Working `v0.1.1` proof-of-work (pure-Python binary `.r1cs` v1 + `.sym` parser, multi-field Z3 prime-field prover across BN254 & Goldilocks, post-`--O1` comparator domain prover + `--O1` linear wire-elimination auto-fallback, `pragma custom_templates;` handling, SARIF 2.1.0 output, GitHub Actions CI, reproducible benchmark suite)
- **Contact:** `unsat.labs@proton.me`

---

## 1. Problem Statement

Zero-knowledge applications securing bridges, rollups, identity protocols, and privacy pools remain disproportionately vulnerable to **under-constrained arithmetic circuits**. Unlike conventional software bugs, an under-constrained R1CS circuit passes 100% of honest-prover unit tests while allowing a malicious prover to forge valid SNARK proofs for arbitrary statements.

Existing open-source tooling leaves a critical gap for day-to-day ZK engineering teams:

1. **Syntactic linters cannot prove semantic soundness.** Bugs such as BN254 `Num2Bits(254)` field aliasing ($x \equiv x + p \pmod{p}$ with both $< 2^{254}$) or cross-component unguarded `LessThan(n)` wrap-around have no missing `<--` / `===` syntax errors — they are purely algebraic properties of the compiled R1CS constraint system over $\mathbb{F}_p$.
2. **Compiler optimizations (`circom --O1` / `--O2`) erase sub-component wire labels.** Tools that rely naively on signal names like `lt.in[0]` break when Circom eliminates linear wires (`wire_id == -1` in `.sym`).
3. **High friction prevents CI adoption.** Heavy academic verification stacks require custom toolchains, Node.js/Rust/Racket builds, or manual specification translation, preventing ZK developers from gating every pull request with automated formal checks and GitHub Code Scanning (SARIF 2.1.0).

### Prior-Art Comparison

| Capability | Syntactic Linters (`circomspect`) | Academic Uniqueness Solvers (`Picus` / `Ecne`) | `unsat-zk` (`v0.1.1`) |
|---|---|---|---|
| **Runtime & CI Footprint** | Rust CLI (source AST heuristics only; no SMT proof) | Heavy Racket / Rosette / Docker or custom SMT toolchain | Lightweight `pip install` pure-Python + `z3-solver` (zero Node.js) |
| **Post-`--O1` Comparator Domain Proving** | Heuristic warning only (high FP/FN across components) | Uniqueness-only (misses deterministic `LessThan`/`GreaterThan` wrap-around) | Semantic R1CS-Z3 domain-overflow prover, even on deterministic `--O1` circuits (`0%` FP on guarded comparators) |
| **Multi-Field & `--O1` Wire Handling** | Source-level only (no compiled `.r1cs` prime semantics) | Primarily BN254 R1CS; sensitive to `--O1` eliminated wires | Native **BN254 + 64-bit Goldilocks** support & automatic `--O1` wire-elimination fallback (`--O0` recompile / explicit inconclusive) |
| **CI Alerts & Counterexample Verification** | Terminal / SARIF syntactic warnings (no witness) | Research logs (no native GitHub Code Scanning SARIF) | Native **GitHub Code Scanning SARIF 2.1.0** + independent pure-Python `mod p` verification on every counterexample |

---

## 2. Working Proof-of-Work (`v0.1.1` Already Shipped)

Rather than requesting funding for an untested idea, `unsat-zk v0.1.1` is already implemented, tested, and MIT-licensed with zero heavy runtime dependencies (`pip install unsat-zk`, Python 3.10+ + `z3-solver`):

- **Native Pure-Python Binary `.r1cs` (iden3 v1) & `.sym` Loader:** Parses compiled `circom --r1cs --sym` artifacts directly without requiring Node.js or `snarkjs`.
- **Sound Static Propagation + Z3 Prime-Field Twin-Witness Prover:**
  - Performs Picus-style fixpoint uniqueness propagation over linear, quadratic, and canonical bit-packing constraints ($2^k < p$).
  - Encodes exact $\mathbb{F}_p$ R1CS semantics into Z3 with integral-domain zero-product splitting, tight linear quotient bounds, and twin-witness square-difference / multiplicative cancellation lemmas.
  - Detects and proves BN254 field aliasing (`VULNERABLE_ALIASING`), output non-determinism (`VULNERABLE_NONDETERMINISTIC`), internal witness malleability (`WEAK_MALLEABLE_INTERNAL`), and sound circuits (`PROVEN_STRONG_UNIQUE`).
  - **Independent Python `mod p` Verification:** Every Z3 `SAT` counterexample is re-verified in pure Python over $\mathbb{F}_p$ before reporting.
- **Post-`--O1` Semantic Comparator Domain Prover:**
  - Infers `LessThan(n)` / `GreaterThan(n)` / `LessEqThan(n)` / `GreaterEqThan(n)` relations directly from R1CS linear equations, surviving `circom --O1` wire elimination.
  - Proves `Num2Bits(n)`-guarded comparators `UNSAT` (**0% false positives**) and emits concrete `mod p` wrap-around counterexamples for unguarded comparators.
- **CI-Ready SARIF 2.1.0, Compiler Edge-Case Hardening & Fast Pre-Scanner:**
  - `unsat verify --format sarif --fail-on-findings` and `unsat scan --format sarif` integrate natively into GitHub Code Scanning and PR gates.
  - Automatically detects `--O1` top-level `main.*` linear wire elimination (`witness_idx == -1`) and recompiles `.circom` sources cleanly with `--O0` (or emits `INCONCLUSIVE_O1_WIRE_ELIMINATED` on pre-compiled `.r1cs` binaries), and cleanly skips Circom 2.1+ non-R1CS `pragma custom_templates;` Plonkish gates (`SKIPPED_CUSTOM_GATES_NON_R1CS`).

### Real-World Scale & Multi-Field Verification

Evaluated offline on real open-source Circom libraries (`lurk-lab/keccak-circom-gadget`, `0xPolygon/pil-stark`, and `iden3/circomlib`) across both **BN254** (254-bit prime) and **Goldilocks** ($p = 2^{64} - 2^{32} + 1$, 64-bit prime) fields:

| Open-Source Circuit / Primitive | Field Prime | R1CS Constraints | Signals | Verdict | Solve Time |
|---|---|---:|---:|---|---:|
| `lurk-lab/keccak-circom-gadget` (`Keccak(256, 256)`, 24 rounds) | BN254 (254-bit) | 239,176 | 239,433 | `PROVEN_STRONG_UNIQUE` | ~37.3s |
| `0xPolygon/pil-stark` (`circuits.bn128/LinearHash(4)`) | BN254 (254-bit) | 1,896 | 1,924 | `PROVEN_STRONG_UNIQUE` | 0.59s |
| `0xPolygon/pil-stark` (`circuits.gl/AliasCheck()`) | Goldilocks (64-bit) | 97 | 161 | `PROVEN_STRONG_UNIQUE` | 0.09s |
| `0xPolygon/pil-stark` (`circuits.gl/Bits2Num_strict()`) | Goldilocks (64-bit) | 98 | 162 | `PROVEN_STRONG_UNIQUE` | 0.07s |
| `0xPolygon/pil-stark` (`circuits.gl/Num2Bits(64)`) | Goldilocks (64-bit) | 65 | 66 | `VULNERABLE_ALIASING` (mod-$p$ verified) | 0.11s |
| `iden3/circomlib` (`AliasCheck`, `--O1` bit-gap) | BN254 (254-bit) | 135 | 136 | `PROVEN_STRONG_UNIQUE` | < 0.15s |

> **Reproducibility & Scalability Note:** Reproduce any row above by compiling the public `.circom` circuit (`circom <circuit>.circom --r1cs --sym --O1`) and running `unsat verify <circuit>.r1cs --sym <circuit>.sym --fail-on-findings`. For large hash gadgets such as 24-round `Keccak(256, 256)` (`239,176` constraints), Picus-style static uniqueness fixpoint propagation discharges deterministic boolean XOR/AND/shift wires directly over the R1CS graph before Z3 twin-witness SMT solving is invoked.

---

## 3. Technical Roadmap, Milestones & Budget ($21,000 Total)

| Milestone | Timeline | Budget (USD) | Share of Grant | Primary Outcome |
|---|---:|---:|---:|---|
| **M1: Modular R1CS Slicing & Multi-Frontend Bridge** | Weeks 1–6 | **$7,000** | 33.3% | Scale verification to multi-gadget rollup circuits & add experimental Noir ACIR support |
| **M2: Annotations, `unsat-action` CI & `snarkjs` Witness Exporter** | Weeks 7–10 | **$6,000** | 28.6% | Zero-config PR gating in GitHub Marketplace + verifiable `.wtns` / `input.json` counterexample exports |
| **M3: Open Ecosystem Corpus, Opt-In Adoption & `v1.0.0` Release** | Weeks 11–16 | **$8,000** | **38.1%** | Public benchmark corpus (`>= 40` templates), maintainer-approved CI adoption & PyPI `v1.0.0` |
| **Total** | **16 Weeks** | **$21,000** | **100.0%** | **Permanent MIT Public Good** |

### Milestone 1 ($7,000 | Weeks 1–6): Modular R1CS Slicing & Multi-Frontend Bridge (Plonky / Noir ACIR)
- **Deliverables:**
  1. **Component-Level Cone-of-Influence Slicing:** Decompose large R1CS circuits (`10,000+` constraints) into verifiable sub-graphs using `.sym` component hierarchies and assume-guarantee summaries (e.g., summarizing proven Poseidon/MiMC hash gadgets as uninterpreted deterministic functions while keeping range/comparator constraints exact).
  2. **Incremental & Parallel Z3 Portfolio:** Multi-worker Z3 verification with per-component caching and deterministic timeouts for CI scalability.
  3. **Noir ACIR / Plonkish Frontend Adapter (Experimental):** Map Noir ACIR arithmetic & range-check opcodes into the shared `CircuitIR` so Noir developers benefit from the same determinism and range-bound prover.
- **Verification Criteria:** Sub-5-second verification on real-world Merkle inclusion & rollup state-transition circuits (`>= 5,000` constraints) with zero false positives on canonical reference implementations.

### Milestone 2 ($6,000 | Weeks 7–10): Developer Ergonomics — `pragma unsat` Annotations, Official GitHub Action & `snarkjs` Witness Exporter
- **Deliverables:**
  1. **Lightweight Specification Annotations (`//@unsat-range`, `//@unsat-unique`, `//@unsat-assume`):** Allow Circom authors to declare intended input domain assumptions or custom output invariants right in comments without breaking `circom` compilation.
  2. **Turnkey GitHub Action (`unsat-labs/unsat-action`):** One-line marketplace workflow compiling Circom or ingesting prebuilt `.r1cs`/`.sym`, uploading SARIF 2.1.0 annotations to GitHub Security tab, and posting human-readable counterexample summaries on PRs.
  3. **Counterexample Witness Export (`.wtns` / `input.json`):** Export twin-witness under-constrained / field-aliasing counterexamples (where circuit inputs are identical) as iden3 binary **`.wtns` witness pairs (`witness_1.wtns`, `witness_2.wtns`)** directly verifiable via `snarkjs wtns check` alongside structured JSON witness diffs; for single-witness unbounded comparator wrap-around findings, export ready-to-replay **`input.json`** files so developers can reproduce vulnerabilities locally.
- **Verification Criteria:** End-to-end PR workflow running in `< 60s` on standard `ubuntu-latest` GitHub runners with full SARIF 2.1.0 validation and automated round-trip `snarkjs wtns check` verification on exported `.wtns` pairs.

### Milestone 3 ($8,000 / 38.1% | Weeks 11–16): Open Ecosystem Verification Corpus & Benchmark Registry
- **Deliverables:**
  1. **Public Verified Benchmark Corpus:** Curate and verify a reproducible suite covering top open-source ZK libraries (`circomlib`, MACI, Semaphore, Merkle commitment and privacy-pool circuits, ECDSA/EdDSA gadgets, zkEmail primitives) under `--O0`, `--O1`, and `--O2`.
  2. **Regression & Soundness Dashboard:** Publish reproducible timing, `UNSAT` coverage rates, and false-positive audits (strict `0%` false-positive bar on formally sound circuits).
  3. **PyPI Release (`unsat-zk v1.0.0`) & Security Auditor Documentation:** Full developer handbook, API reference, and video/written walkthroughs for ZK teams integrating formal verification into CI.
- **Verification Criteria:** Public benchmark report verifying `>= 40` real-world open-source Circom templates with reproducible commands and `100%` passing CI across Python 3.10–3.13.

---

## 4. Public-Good Impact & Open-Source Commitment

- **100% Permissive MIT License:** All source code, binary `.r1cs` tooling, SARIF reporters, benchmark fixtures, and GitHub Action workflows remain permanently open-source under the MIT license with no proprietary paywalls or closed-core restrictions.
- **Direct Ecosystem Benefit:** Lowers the barrier to formal verification from specialized audit engagements to an automated, sub-minute PR check accessible to every Circom and ZK developer building on Ethereum and L2 rollups.
- **Reproducibility First:** Every claimed detection ships with an independently verified `mod p` witness counterexample; every claimed proof ships with reproducible benchmark artifacts runnable offline in CI.

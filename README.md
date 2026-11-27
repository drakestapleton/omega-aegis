# `omega-aegis` — Sovereign Zero-SHA, Quantum-Immune & Post-$P=NP$ Fail-Stop Cryptographic Suite

> **Plain-English Summary:**
> Modern security relies on computational assumptions (SHA-2, AES, RSA, ECC, lattices) inside complex C/OpenSSL stacks full of memory-safety bugs. If a future quantum computer scales up, public-key crypto breaks; if **$P = NP$** ever proves true, **every** computational hash and short-key cipher on Earth — including SHA-256, SHA-3, AES-256, and any new short-key cipher we invent — breaks simultaneously.
>
> **`omega-aegis`** is an **open-source, zero-SHA, zero-AES, zero-ChaCha, zero-RSA/ECC, zero-C, zero-libc, zero-heap** sovereign cryptographic and fail-stop engine built from scratch in pure seeded **Omega (`om2`)**, backed by **Wolfram mathematical receipts** and **24 zero-Mathlib Lean 4 machine-checked proofs**.
>
> **Start Here — Read & Verify Independently:**
> - **Formal White Paper:** [`WHITEPAPER.md`](WHITEPAPER.md)
> - **24-Theorem Zero-Mathlib Lean 4 Proof (`lean docs/proofs/OmegaAegisProof.lean`):** [`docs/proofs/OmegaAegisProof.lean`](docs/proofs/OmegaAegisProof.lean)
> - **Verbatim Lean 4.36.0 Verification Receipt:** [`docs/evidence/lean4_receipt.txt`](docs/evidence/lean4_receipt.txt)
> - **Wolfram Mathematical Receipts:** [`docs/evidence/wolfram_receipts.md`](docs/evidence/wolfram_receipts.md)
> - **Public Mirrors:** `https://interplane.io/drakestapleton/omega-aegis.git` · `https://github.com/drakestapleton/omega-aegis`
>
> It separates what mathematics can prove unconditionally from what relies on computational hardness:
> 1. **Layer 1 (`IT-CORE` — Unconditional / Survives BOTH Quantum AND $P = NP$):** Vernam One-Time Pad confidentiality ($I(M; C) = 0$) + **Dual-Mersenne-127 (`DM127-MAC`)** universal polynomial authentication over the prime field $\mathbb{F}_{2^{127}-1}$ (deterministic **100.000% catch** on any single-block 1-bit flip; single-attempt $q = 1$ forgery probability $\le (3 d_{\mathrm{frame}} / 2^{127})^2$ enforced by sticky `HALT`, with $d_{\mathrm{frame}} = 7 + \lceil \mathrm{adLen}/15 \rceil + \lceil \mathrm{ctLen}/15 \rceil \le 4,651$, strictly better than $2^{-225}$ conservative / $2^{-229}$ uniform across all supported frames up to 64 KiB + 4 KiB AD even against an omniscient $P = NP$ + infinite-quantum adversary) + unconditional **Shamir $(t, n)$ secret sharing** over $\mathbb{F}_{2^{127}-1}$.
> 2. **Layer 2 (`OM-HELIX-1024` — Sovereign Original Post-Quantum Sponge):** A clean-sheet, non-NIST, zero-table **1024-bit 4-strand braided permutation** ($r = 256$ b, $c = 768$ b, 24 rounds, 512-bit key, odd-group bilinear law $a \odot b = a + b + 2ab \bmod 2^{64}$ + downward xorshift + cross-strand Toffoli involution + Wolfram fifth-root-of-prime round constants). Under $P \neq NP$, its finite-output targets are bounded strictly by $\min(n, c)$: for **512-bit hashes/MACs** ($n = 512, c = 768$), $\min(n, c)/2 = 256$-bit classical collision & Grover preimage resistance, $\min(n, c)/3 = 512/3 \approx 170.6$-bit quantum BHT collision resistance, and $256$-bit Grover key recovery; for **256-bit envelope `Tag_B`** ($n = 256, c = 768$), $256$-bit online forgery, $128$-bit Grover ($\min(n, c)/2$), and $\approx 85.3$-bit BHT ($\min(n, c)/3$). Capacity $c = 768$ supports up to $c/2 = 384$-bit classical/Grover and $c/3 = 256$-bit BHT only for $\ge 768$-bit XOF outputs.
> 3. **Layer 3 (`HALT-SEAL` — 1-Bit Tamper → Total System Halt):** Every invocation starts with a mandatory boot self-test (`M127` + Fermat inversion + golden `OM-HELIX-1024` KATs + 4 live 1-bit tamper probes across ciphertext, wire nonce, `Tag_A`, and `Tag_B`). Every `DM127-MAC` runs **dual redundant algebraic evaluators** (Horner AND Even/Odd Estrin) to trap CPU/RAM bit-flip faults (`trap 8` / exit `108`). `vault.state` pins a mode policy byte (`gState[6]`, default `IT_REQUIRED`) blocking $P = NP$ wire downgrade to `pq`, guards `seq` against `u64::MAX` wraparound, commits monotonic `seq` + `pad_cursor` to `vault.state` **before** emitting any ciphertext (`cmd_seal`) or plaintext (`cmd_open`) so I/O failures can never cause a two-time pad, and any 1-bit flip in an envelope, header, AD, wire nonce, tag, state file, share, or sealed binary **releases 0 bytes of plaintext**, **zeroes all global secret buffers (`dit 1` + `scrub 512`)**, and **trips a sticky `HALT` latch** in `vault.state` refusing all future operations until an explicit fresh-key recovery ceremony.

- **Distribution Scope:** **PUBLIC OPEN SOURCE (Apache-2.0)** — published on Interplane (`https://interplane.io/drakestapleton/omega-aegis.git`) and mirrored on GitHub (`https://github.com/drakestapleton/omega-aegis`). Anyone can verify the 24 Lean 4 theorems offline with `lean docs/proofs/OmegaAegisProof.lean` (zero Mathlib required).
- **Platforms Verified:**
  - **macOS Apple Silicon (`a64macos`):** `bin/omega-aegis-macos` (`133,232 B` native ARM64 Mach-O, `sha256: 0f82ccbf...`, compiled by `~/.local/bin/omc`)
  - **DGX Spark Linux AArch64 (`a64linux`, Cortex-X925 `CPU 7`):** `96,892 B` static ELF (`sha256: e7a9ce9c...`, zero libc, zero dynamic linker, compiled by `seed/out/omc` `sha256: 28fca13d...`)
- **Verification Status:** `VERIFIED` (host native Apple Silicon + DGX Spark Grace AArch64 + clean-room Python bit-exact parity + Wolfram receipts + Lean 4 proofs).

---

## Honest Mathematical Truth: Quantum vs. $P = NP$ (Zero Snake Oil)

Before trusting any cryptographic claim, inspect what mathematics actually guarantees and what it forbids:

| Threat Model | `MODE 1: it` (`IT-CORE`) | `MODE 2: cascade` (Default Hybrid) | `MODE 3: pq` (`OM-HELIX-1024`, explicit `init ... pq` opt-in) |
|---|---|---|---|
| **Classical Attacker** | **Unconditionally Unbreakable** (Shannon + Carter-Wegman) | **Unconditionally Unbreakable** (Layer 1 alone suffices) | 512-bit hash: **256-bit** collision ($\min(n,c)/2$), 512-bit key; 256-bit `Tag_B`: 256-bit online forgery / 128-bit tag collision *(subject to external cryptanalysis)* |
| **Large Quantum Computer (Shor + Grover + BHT)** | **Unconditionally Unbreakable** (0 quantum speedup possible) | **Unconditionally Unbreakable** (Layer 1 alone suffices) | 512-bit hash: **256-bit** Grover preimage & key ($\min(n,c)/2$), **170.6-bit** BHT collision ($\min(n,c)/3$); 256-bit `Tag_B`: **128-bit** Grover / **85.3-bit** BHT *(under $P \neq NP$; $c/2=384$ / $c/3=256$ only for $\ge 768$-bit XOF)* |
| **$P = NP$ Oracle (All One-Way Functions Dead)** | **UNCONDITIONALLY SURVIVES** (requires physical TRNG pad; default vault policy blocks `pq` wire downgrade) | **UNCONDITIONALLY SURVIVES** (Layer 2 falls, Layer 1 still holds with 0-bit leakage & $< 2^{-225}$ conservative $q=1$ forgery bound; vault policy blocks `pq` wire downgrade) | **BREAKS** (Shannon 1949 / Impagliazzo 1995: NO short-key cipher or hash can survive $P = NP$) |
| **Pad Requirement** | `64 B + len(M)` single-use pad per message | `64 B + len(M)` single-use pad + 64 B key | 64 B key only (no pad) |
| **Any Single 1-Bit Flip** | **100% Deterministic HALT** + sticky latch | **100% Deterministic HALT** + sticky latch | **HALT** + sticky latch |

### What Is NOT Built / NOT Qualified Yet (Explicit Limits)
1. **True $P=NP$ Entropy Source:** `padgen` currently reads `/dev/urandom` (an OS CSPRNG). If $P = NP$ holds, any computational CSPRNG is predictable — true $P=NP$-proof operation requires feeding `pad` files generated by a **physical hardware TRNG / optical QRNG** and exchanged out-of-band (or via QKD).
2. **External Cryptanalysis of `OM-HELIX-1024`:** `OM-HELIX-1024` is a **brand-new sovereign permutation**. We machine-proved its exact 1024-bit bijectivity in Lean 4 and measured `49.84%` Round-1 / `49.99%` Round-2 / `50.01%` Round-3 / `49.94%` Round-24 Strict Avalanche diffusion across all 1,024 bits (with a 24-round margin), **but a new computational cipher is NEVER production-qualified until it survives years of independent third-party differential, linear, algebraic, and integral cryptanalysis.** Always use `cascade` or `it` mode when provable security is required.
3. **Static Zero-Heap Buffer Ceilings:** Because `omega-aegis` uses zero heap allocation (eliminating all heap corruption and UAF bugs), single-message payloads are bounded to `65,536 B` (`64 KiB`), pad slabs to `131,072 B` (`128 KiB`), and `seal-file` / `verify-file` targets to `262,144 B` (`256 KiB`). Oversized files fail closed (`exit 3`, never silently truncated). Streaming multi-chunk framing is not built yet.
4. **Hardware Side Channels Beyond `dit 1`:** All operations run under ARM64 `dit 1` (Data Independent Timing) with branchless constant-time field arithmetic and `scrub 512` zeroization on exit, but physical power/EM side-channel leakage on bare silicon has NOT been measured (`NOT_RUN`).
5. **Local Storage & Unkeyed Share Seal Scope:** Pad tape erasure relies on the OS filesystem (`vault.state` advances `pad_cursor` monotonically and refuses reuse); physical SSD wear-leveling zero-overwrite is outside userspace control. `vault.state`'s local disk MAC (`hx_state_mac512`) assumes local state-file integrity under a trusted endpoint, and Shamir's 256-bit per-share seal (`sh_seal_share`) is an **unkeyed** `OM-HELIX-1024` integrity checksum (catches accidental bit-flips and non-canonical field encodings, not an active adversary who replaces a share and recomputes the unkeyed seal).

---

## Verified Evidence & Measured Results

All numbers below were measured directly on hardware; unit conversions for the Wolfram baseline are recorded in [`docs/evidence/wolfram_receipts.md`](docs/evidence/wolfram_receipts.md).

### 1. Exhaustive Every-Single-Bit Flip Torture (`tests/verify_aegis.py`, 5,432 Bits Across All 3 Modes + State)
| Target | Total Bits Flipped Individually | Halted & Rejected | Plaintext Bytes Leaked | Sticky HALT Latch Tripped |
|---|---:|---:|---:|---:|
| `CASCADE` Envelope (37 B msg → 173 B: hdr, nonce, CT, Tag_A, Tag_B) | **1,384 / 1,384** | **1,384 (100.00%)** | **0** | **1,384 / 1,384** |
| `IT-ONLY` Envelope (37 B msg → 173 B: hdr, nonce, CT, Tag_A, zero Tag_B) | **1,384 / 1,384** | **1,384 (100.00%)** | **0** | **1,384 / 1,384** |
| `PQ-SPONGE` Envelope (37 B msg → 173 B: hdr, nonce, CT, zero Tag_A, Tag_B) | **1,384 / 1,384** | **1,384 (100.00%)** | **0** | **1,384 / 1,384** |
| `vault.state` File (160 B, incl. policy byte `gState[6]`) | **1,280 / 1,280** | **1,280 (100.00%)** | **0** | N/A (state rejected) |
| Non-Canonical `Tag_A` Boundary Suite (Lane 1 & 2 top-bit + exact $M_{127} = 2^{127}-1$) | **4 / 4** | **4 (`exit 81`)** | **0** | **4 / 4** |
| $P = NP$ Downgrade (`open` 3× forged `pq` + `seal` downgrade latch) | **4 / 4** | **4 (`exit 77`)** | **0** | **4 / 4** |
| Non-Zero AD (`1..4096 B`, max `69,768 B` frame) Parity, AD Flip & AD/CT Shift | **4 valid + 8 attacks** | **8 / 8 (`exit 77`/`81`)** | **0** | **8 / 8** |
| State Commit-Before-Emit (RO-state no-2TP), `seq = u64::MAX`, Corrupt `padCursor`, `parseDecU64` 5× | **8 / 8** | **8 / 8 (`exit 3`/`79`/`77`/`2`)** | **0** | Latched on `seq`/downgrade |
| Self-Binary Anti-Virus Manifest (`omega-aegis`) + 256 KiB Exact/+1 B | 10 offsets + 5 manifest + 256 KiB | **17 / 17 (100.00%)** | N/A | N/A (`exit 77`/`3`) |
| Shamir `(3, 5)` & `(16, 16)` Shares (128 B each) | 7 bit-flips + 2 non-canonical $M_{127}$ + mismatched `n` (w/ recomputed seal) + dup + under-threshold | **12 / 12 (100.00%)** | **0** | N/A (`exit 82` / `2`) |
| Live Horner ≠ Estrin CPU Fault Probe | 1-bit internal ALU fault | **1 / 1 (`trap 8`, `exit 108`)** | **0** | Hardware fail-stop |

### 2. Cross-Platform Measured Performance (Pure Scalar OM-2 Under `dit 1`, Zero C / Zero SIMD)
- **Wolfram-converted initial baseline (`dca1c98`)** ([`docs/evidence/wolfram_receipts.md`](docs/evidence/wolfram_receipts.md), Receipt 7):

| Operation | Apple Silicon MacBook (`a64macos`) | DGX Spark Cortex-X925 `CPU 7` (`a64linux`) |
|---|---:|---:|
| **`OM-HELIX-1024` 512-bit Hash (64 KiB)** | `21.043 MB/s` (`47.521 ns/B`, `3,114,341 ns`) | **`30.241 MB/s`** (`33.068 ns/B`, `2,167,142 ns`) |
| **`DM127-MAC` 64 KiB (2 lanes × Horner+Estrin = 4× evals)** | `39.035 MB/s` (`25.618 ns/B`, `1,678,885 ns`) | **`46.433 MB/s`** (`21.536 ns/B`, `1,411,410 ns`) |
| **Full `CASCADE` AEAD (4 KiB: OTP + Helix + Dual DM127 + HelixMAC)** | `7.7580 MB/s` (`527,968 ns`) | **`11.040 MB/s`** (`371,022 ns`) |

- **Current post-hardening verbatim `bench_raw` receipts** (`96,892 B` Spark static ELF / `133,232 B` macOS Mach-O, captured before torture loop):
  - **DGX Spark (`docs/evidence/spark_verification_results.json`):** `helix1024_64k_ns=2168815`, `dm127_64k_ns=1406837`, `cascade_4k_ns=370490`
  - **MacBook Apple Silicon (`docs/evidence/verification_results.json`):** `helix1024_64k_ns=3958286`, `dm127_64k_ns=1597052`, `cascade_4k_ns=521976`

### 3. `OM-HELIX-1024` Strict Avalanche Criterion (256 trials × 1,024 bits)
- Exact Round Invertibility: **`500 / 500` exact** (`invRound(round(s)) == s`)
- Mean Bit-Flip Diffusion (Ideal = `50.000%`):
  - Round 1: **`49.842%`**
  - Round 2: **`49.989%`**
  - Round 3: **`50.007%`**
  - Round 24: **`49.935%`** (per-bit min/max across all 1,024 bits: `39.06%` / `60.55%`)

### 4. Machine-Checked Lean 4 Proofs (`docs/proofs/OmegaAegisProof.lean`)
Self-contained, zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.36.0 proof verified on DGX Spark AArch64 (`LEAN_EXIT=0`, `8.682 s`, `0` errors, `0` warnings, `24 / 24` theorems using strictly subsets of `[propext, Classical.choice, Quot.sound]`, `sha256: 042a6e4ad905478f19a8efad12660834b90aa88a066ccd8934e48d13ab7e88c7`) covering:
1. `otp_bijective` & `otp_unique_key` — Shannon Perfect Secrecy ($I(M; C) = 0$)
2. `dm127_single_block_nonzero` & `single_bit_not_dvd_m127` — 100% deterministic single-block 1-bit flip catch
3. `AField.poly_roots_le_degree` — Lagrange root bound proved from scratch (establishes unconditional $\le (d/(p-1))^2$ forgery bound)
4. `AField.shamir_t2_perfect_secrecy` — Zero-leakage Shamir secret sharing over any field
5. `horner_eq_estrin_mod` & `estrin_fault_detected` — Exact equivalence of redundant Horner & Estrin evaluators + negative control
6. `limb5_cols_lt_u64` & `limb5_mul_exact_mod_m127` — Exactness & zero-overflow proof of our 5-limb `(26,26,26,26,23)` `om/10_m127_field.om` multiplier (which caught a real edge case during design before coding!)
7. `odd_group_bijective`, `xorshift17_bijective`, `xorshift29_bijective`, `toffoli_involutive`, `helix1024_round_bijective` — Exact 1024-bit bijectivity of `OM-HELIX-1024`
8. `halt_latch_absorbing`, `pad_disjoint_monotonic`, `halted_trace_never_releases`, `broken_vault_leaks_after_tamper` — Fail-stop vault state machine safety + non-vacuity negative control
9. `m127_lucas_lehmer_zero` — Kernel-checked 126-step Lucas-Lehmer primality witness for $M_{127} = 2^{127} - 1$
10. `m127_strict_decode_iff_canonical`, `policy_it_required_blocks_pq`, `seq_u64_step_strict_mono`, & `parse_dec_u63_step_safe` — Exact iff characterization of `m127_load16_strict` canonical wire decode ($< M_{127}$, top bit 0), mode-policy downgrade exclusion blocking `PQ_SPONGE` on IT-required vaults, strict `u64` sequence non-wraparound guard, and checked `i63` decimal parser overflow exclusion

See [`docs/evidence/lean4_receipt.txt`](docs/evidence/lean4_receipt.txt) for verbatim Lean 4 verification and axiom audit output.

---

## Quick Usage

```sh
# 1. Build native binary (auto-detects macOS a64macos or Linux a64linux)
sh scripts/build.sh

# 2. Run built-in boot self-test & live Horner!=Estrin hardware-fault trap probe
./bin/omega-aegis-macos self-test
./bin/omega-aegis-macos fault-probe    # exits 108 (trap 8)

# 3. Generate 512-bit master key & OTP pad tape, initialize sender & receiver fail-stop states
#    Default init enforces IT_REQUIRED (accepts it/cascade only, blocks pq downgrade).
#    Pass optional policy [it|cascade|pq] to pin a single mode (pq requires explicit opt-in).
./bin/omega-aegis-macos keygen /tmp/master.key
./bin/omega-aegis-macos padgen /tmp/otp.pad 65536
./bin/omega-aegis-macos init /tmp/sender.state /tmp/master.key /tmp/otp.pad
./bin/omega-aegis-macos init /tmp/receiver.state /tmp/master.key /tmp/otp.pad

# 4. Seal (modes: it | cascade | pq) and Open
./bin/omega-aegis-macos seal cascade /tmp/sender.state /tmp/master.key /tmp/otp.pad /tmp/plain.txt /tmp/msg.aegs
./bin/omega-aegis-macos open /tmp/receiver.state /tmp/master.key /tmp/otp.pad /tmp/msg.aegs /tmp/out.txt

# 5. Shamir (3, 5) threshold key split & combine over F_{2^127 - 1}
./bin/omega-aegis-macos split 3 5 /tmp/master.key /tmp/keyshare
./bin/omega-aegis-macos combine 3 /tmp/recovered.key /tmp/keyshare.1 /tmp/keyshare.3 /tmp/keyshare.5

# 6. Seal & verify the omega-aegis binary itself against 1-bit virus patches
./bin/omega-aegis-macos seal-file /tmp/master.key ./bin/omega-aegis-macos /tmp/aegis.agmf
./bin/omega-aegis-macos verify-file /tmp/master.key ./bin/omega-aegis-macos /tmp/aegis.agmf

# 7. Run full 7-suite verification & 5,432-bit exhaustive tamper torture
python3 tests/verify_aegis.py
```

---

## Repository Layout
- [`om/00_common.om`](om/00_common.om) — Wolfram 5th-root-of-prime constants, I/O, constant-time primitives, `dit 1` / `scrub`.
- [`om/10_m127_field.om`](om/10_m127_field.om) — Constant-time 5-limb `(26,26,26,26,23)` $\mathbb{F}_{2^{127}-1}$ arithmetic & Fermat inversion.
- [`om/20_dm127_mac.om`](om/20_dm127_mac.om) — Dual-Mersenne-127 unconditional MAC with redundant Horner & Estrin fault trap.
- [`om/30_helix1024.om`](om/30_helix1024.om) — Sovereign `OM-HELIX-1024` 1024-bit 4-strand sponge, 512-bit hash, XOF, and MAC.
- [`om/40_shamir.om`](om/40_shamir.om) — Unconditional Shamir $(t, n)$ secret sharing over $\mathbb{F}_{2^{127}-1}$ with per-share seals.
- [`om/50_aegis_vault.om`](om/50_aegis_vault.om) — `AEGS` envelope, `IT-ONLY`/`CASCADE`/`PQ-SPONGE`, sticky HALT `vault.state`, boot self-test.
- [`om/60_cli.om`](om/60_cli.om) — Standalone zero-libc CLI & native benchmark.
- [`docs/proofs/OmegaAegisProof.lean`](docs/proofs/OmegaAegisProof.lean) — Self-contained Lean 4 machine-checked proofs.
- [`docs/evidence/wolfram_receipts.md`](docs/evidence/wolfram_receipts.md) — Verbatim Wolfram mathematical receipts.
- [`docs/evidence/verification_results.json`](docs/evidence/verification_results.json) — Apple Silicon macOS verification receipt.
- [`docs/evidence/spark_verification_results.json`](docs/evidence/spark_verification_results.json) — DGX Spark Linux AArch64 verification receipt.
- [`docs/evidence/lean4_receipt.txt`](docs/evidence/lean4_receipt.txt) — Verbatim Lean 4 proof & `#print axioms` output.
- [`docs/evidence/HELIX1024SUMS.txt`](docs/evidence/HELIX1024SUMS.txt) — Sovereign zero-SHA `OM-HELIX-1024` 512-bit source & receipt digests.
- [`docs/evidence/SHA256SUMS.txt`](docs/evidence/SHA256SUMS.txt) — Standard `shasum -a 256 -c` integrity manifest (verify from repo root).
- [`tests/aegis_ref.py`](tests/aegis_ref.py) — Clean-room independent Python mathematical oracle.
- [`tests/verify_aegis.py`](tests/verify_aegis.py) — 7-suite verification, 5,432-bit exhaustive tamper torture, and SAC cryptanalysis.

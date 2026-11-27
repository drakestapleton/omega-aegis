# OMEGA-AEGIS: A Sovereign, Zero-SHA, Fail-Stop Cryptographic Architecture for Post-Quantum and Post-$P=NP$ Environments

**Author:** Drake Stapleton (AienOS / Sovereign Intelligence™)  
**Version:** 1.0 · **Commit Baseline:** `omega-aegis` (`main`) · **License:** Apache-2.0  
**Public Repositories (Verify Everything Yourself):**
- **Interplane (Primary):** `https://interplane.io/drakestapleton/omega-aegis.git`
- **GitHub Mirror (Browsable):** [github.com/drakestapleton/omega-aegis](https://github.com/drakestapleton/omega-aegis)
- **Machine-Checked Lean 4 Proofs (Zero Mathlib):** [docs/proofs/OmegaAegisProof.lean](https://github.com/drakestapleton/omega-aegis/blob/main/docs/proofs/OmegaAegisProof.lean)
- **Verbatim Lean 4.36.0 Verification Receipt:** [docs/evidence/lean4_receipt.txt](https://github.com/drakestapleton/omega-aegis/blob/main/docs/evidence/lean4_receipt.txt)
- **Wolfram Mathematical Receipts:** [docs/evidence/wolfram_receipts.md](https://github.com/drakestapleton/omega-aegis/blob/main/docs/evidence/wolfram_receipts.md)

---

## Abstract

Contemporary cryptographic infrastructure rests on two fragile foundations: computational hardness assumptions (RSA, elliptic curves, AES, SHA-2/SHA-3, and structured lattices) implemented inside sprawling C/C++ libraries (`OpenSSL`, `BoringSSL`) historically plagued by memory corruption and parser differentials. A cryptographically relevant quantum computer (CRQC) breaks classical public-key exchange and signatures via Shor's algorithm while quadratically weakening symmetric primitives via Grover's algorithm and cubic-root BHT collision search. More fundamentally, in Impagliazzo's *Algorithmica* world where a practical polynomial-time solver establishes $P = NP$, **every** computational one-way function, collision-resistant hash, block cipher, and lattice scheme collapses simultaneously.

We present **`omega-aegis`**, an open-source, zero-dependency, zero-SHA, zero-AES, zero-C, zero-libc, zero-heap cryptographic and fail-stop vault written completely in pure seeded **Omega (`om2`)**. `omega-aegis` compiles natively to a **`133,232`-byte (`130.11 KiB`)** Apple Silicon ARM64 Mach-O binary and a **`96,892`-byte (`94.62 KiB`)** static Linux AArch64 ELF binary. The architecture explicitly separates unconditionally provable information-theoretic guarantees from computational assumptions across three defense-in-depth layers:

1. **Layer 1 (`IT-CORE`):** Vernam One-Time Pad confidentiality ($I(M; C) = 0$) combined with **Dual-Mersenne-127 (`DM127-MAC`)** universal polynomial authentication over the prime field $\mathbb{F}_{2^{127}-1}$—yielding a deterministic **100.000% catch rate** on any single-block 1-bit flip and an unconditional single-attempt ($q = 1$) forgery probability bounded strictly below $2^{-226.46}$ (conservative) / $2^{-229.63}$ (uniform) across maximum-size frames even against an unbounded $P = NP$ + infinite-quantum adversary—plus unconditional Shamir $(t, n)$ secret sharing over $\mathbb{F}_{2^{127}-1}$.
2. **Layer 2 (`OM-HELIX-1024`):** A clean-sheet, non-NIST, zero-table **1,024-bit, 4-strand braided sponge permutation** ($r = 256\text{ b}, c = 768\text{ b}$, 24 rounds) combining the odd-group bilinear law $a \odot b = a + b + 2ab \pmod{2^{64}}$, downward xorshifts, cross-strand Toffoli involutions, and fifth-root-of-prime nothing-up-my-sleeve constants. We explicitly report finite-width quantum bounds capped by $\min(n, c)$ rather than capacity ceilings alone.
3. **Layer 3 (`HALT-SEAL`):** Mandatory boot self-test, **dual redundant algebraic MAC evaluation** (Horner and Even/Odd Estrin) trapping internal CPU/RAM bit-flip faults via hardware `trap 8` (`exit 108`), state-before-output monotonic commits eliminating two-time pads on I/O failure, ARM64 `dit 1` data-independent timing + `scrub 512` memory zeroization, and a sticky `HALT` latch refusing all future operations upon any 1-bit tamper.

Every core mathematical theorem—24 top-level theorems including Shannon secrecy, Lagrange's polynomial root bound, 5-limb `u64` overflow-free multiplication over $\mathbb{F}_{2^{127}-1}$, exact 1,024-bit round bijectivity, Lucas-Lehmer primality of $M_{127} = 2^{127}-1$, canonical decoding, policy-downgrade blocking, and fail-stop trace non-leakage—is machine-checked in self-contained **Lean 4.36.0** with **zero Mathlib dependencies, zero `sorry`, and zero `native_decide`**. Hardware execution across Apple Silicon and NVIDIA DGX Spark (Grace Cortex-X925) confirms **`5,432 / 5,432`** individual 1-bit envelope and state flips rejected with **`0` plaintext bytes leaked**.

---

## 1. Threat Model & Mathematical Honesty (Impagliazzo's Boundary)

A common failure in "quantum-proof" marketing is conflating **post-quantum computational cryptography** with **unconditional information-theoretic security**. Mathematics draws an immovable line between the two:

| Adversary Capability | Standard Stack (`RSA/ECC/AES/SHA`) | `omega-aegis` `MODE 1: it` (`IT-CORE`) | `omega-aegis` `MODE 2: cascade` (Default) | `omega-aegis` `MODE 3: pq` (`OM-HELIX-1024`) |
|---|---|---|---|---|
| **Classical PPT Adversary** | Secure (barring C/OpenSSL CVEs) | **Unconditionally unbreakable** | **Unconditionally unbreakable** | `256`-bit collision (`512`-bit hash); `512`-bit key *(unreviewed)* |
| **CRQC (Shor + Grover + BHT)** | RSA/ECC **broken**; AES-128 → `64` b; SHA-256 → `85.3` b BHT | **Unconditionally unbreakable** (`0` quantum speedup) | **Unconditionally unbreakable** (Layer 1 holds alone) | `512`-bit hash: **`256`-bit** Grover key/preimage, **`170.67`-bit** BHT, **`204.8`-bit** CNS; `≥768`-bit XOF: **`384`-bit** Grover, **`256`-bit** BHT |
| **Practical `P = NP` Oracle (*Algorithmica*)** | **Total collapse** (SHA-2, SHA-3, AES, ML-KEM, ML-DSA all break) | **Unconditionally survives** *(given physical TRNG pad)* | **Unconditionally survives** (Layer 2 breaks; Layer 1 holds with `0`-bit leak & $< 2^{-226.46}$ forgery bound) | **Breaks** (Shannon 1949 / Impagliazzo 1995: no short-key cipher or hash survives `P = NP`) |
| **Single 1-Bit Flip Anywhere** | Depends on app framing & C parser hygiene | **100% deterministic HALT** + sticky latch | **100% deterministic HALT** + sticky latch | **HALT** + sticky latch |
| **CPU / ALU Bit-Flip Glitch During MAC** | Silent corruption or forgeable tag | **Hardware `trap 8` (`exit 108`)** via Horner ≠ Estrin | **Hardware `trap 8` (`exit 108`)** via Horner ≠ Estrin | Depends on `OM-HELIX-1024` KAT/self-test |

> [!IMPORTANT]
> **The Fundamental Physical Tradeoff:** By Shannon's theorem, no system can achieve unconditional secrecy against a $P = NP$ or unbounded adversary without pre-shared true physical entropy at least as long as the plaintext plus one-time authentication keys (`64 B + len(M)` per frame). Information-theoretic cryptography therefore protects **sovereign pre-paired links** (e.g., MacBook ↔ DGX Spark ↔ sovereign mesh nodes using physically couriered TRNG NVMe pads, where 1 TB holds `240,384,615` authenticated 4 KiB frames), while open-internet connections to unacquainted peers require post-quantum computational protocols (`om/tls` ML-KEM + stateless hash-based signatures).

---

## 2. System Architecture

```mermaid
flowchart TD
    IN["Plaintext M + AAD A + Vault State (seq, pad_cursor, policy)"]
    BOOT["Boot Self-Test: M127 + FermatInv + Horner==Estrin + HELIX KATs + 4x 1-Bit Probes"]
    POL{"Policy Gate: gState[6] == IT_REQUIRED?"}
    SEQ{"Monotonic Check: seq < u64::MAX & pad_cursor + need <= pad_total?"}
    L1["Layer 1 (IT-CORE): Vernam OTP C_1 = M XOR Pad_msg + Dual-Mersenne-127 MAC (Horner & Estrin)"]
    ALU{"Hardware Fault Check: Horner == Estrin?"}
    TRAP["Hardware trap 8 (exit 108) - Zero Release"]
    L2["Layer 2 (OM-HELIX-1024): 24-Round 4-Strand Sponge Stream C = C_1 XOR XOF + 256-bit Tag_B"]
    COMMIT["State-Before-Output Commit: Persist updated seq & pad_cursor to vault.state (MACed)"]
    OUT["Emit 72B AEGS Header || AAD || CT || 32B Tag_A || 32B Tag_B + Scrub RAM (dit 1, scrub 512)"]
    HALT["Sticky HALT Latch (gState[5]=1) + 0 Bytes Released + Scrub RAM"]

    IN --> BOOT
    BOOT -->|Pass| POL
    BOOT -->|Fail| HALT
    POL -->|pq Blocked| HALT
    POL -->|Allowed| SEQ
    SEQ -->|Wrap / Exhaust| HALT
    SEQ -->|OK| L1
    L1 --> ALU
    ALU -->|Mismatch| TRAP
    ALU -->|Exact Match| L2
    L2 --> COMMIT
    COMMIT -->|I/O Error| HALT
    COMMIT -->|Persisted| OUT
```

### 2.1 Zero-C, Zero-Heap Seeded Omega Runtime
All cryptographic code resides in seven pure seeded-Omega (`om2`) modules under `om/`:
- [om/00_common.om](https://github.com/drakestapleton/omega-aegis/blob/main/om/00_common.om) — Wolfram fifth-root-of-prime tables, constant-time byte equality (`ctEqBytes`), bounded decimal parsing (`parseDecU64`), ARM64 `dit 1` / `scrub 512`, and global secret zeroization (`zeroGlobalSecrets`).
- [om/10_m127_field.om](https://github.com/drakestapleton/omega-aegis/blob/main/om/10_m127_field.om) — Branchless 5-limb `(26, 26, 26, 26, 23)` arithmetic over $\mathbb{F}_{2^{127}-1}$, canonical decoding (`m127_load16_strict`), and Fermat inversion $a^{p-2} \bmod p$.
- [om/20_dm127_mac.om](https://github.com/drakestapleton/omega-aegis/blob/main/om/20_dm127_mac.om) — Dual-lane Carter-Wegman polynomial MAC over $\mathbb{F}_{2^{127}-1}$ with dual redundant Horner & Even/Odd Estrin fault detection.
- [om/30_helix1024.om](https://github.com/drakestapleton/omega-aegis/blob/main/om/30_helix1024.om) — Sovereign 1,024-bit `OM-HELIX-1024` permutation, 512-bit hash, keyed XOF stream, and 256/512-bit MACs.
- [om/40_shamir.om](https://github.com/drakestapleton/omega-aegis/blob/main/om/40_shamir.om) — Unconditional Shamir $(t, n)$ secret sharing over $\mathbb{F}_{2^{127}-1}$ (`2 <= t <= n <= 16`) with cross-share $n$-consistency checks.
- [om/50_aegis_vault.om](https://github.com/drakestapleton/omega-aegis/blob/main/om/50_aegis_vault.om) — `AEGS` envelope engine, `AGST` `vault.state` state machine (`160 B`), `AGMF` file/binary seal manifest (`144 B`), and mandatory boot self-test.
- [om/60_cli.om](https://github.com/drakestapleton/omega-aegis/blob/main/om/60_cli.om) — Standalone zero-libc CLI, state-before-output seal/open orchestrator, and native hardware microbenchmark.

Static memory ceilings (`64 KiB` message, `4 KiB` AAD, `128 KiB` pad slab, `256 KiB` file seal) eliminate heap corruption, use-after-free, and allocator metadata leaks entirely; oversized inputs fail closed (`exit 3`) rather than silently truncating.

---

## 3. Layer 1 Specification: `IT-CORE` (Unconditional Confidentiality & Authentication)

### 3.1 Prime Field $\mathbb{F}_{M_{127}}$ and Overflow-Free 5-Limb Arithmetic
We operate over the Mersenne prime field $\mathbb{F}_p$ where:
$$p = M_{127} = 2^{127} - 1 = 170{,}141{,}183{,}460{,}469{,}231{,}731{,}687{,}303{,}715{,}884{,}105{,}727 = \text{0x7fffffffffffffffffffffffffffffff}$$
Primality is independently confirmed by Wolfram (`PrimeQ[2^127 - 1] == True`) and **kernel-checked in Lean 4** via the 126-step Lucas-Lehmer witness `m127_lucas_lehmer_zero` ($s_{125} \equiv 0 \pmod{M_{127}}$).

Because `om2` operates on native 64-bit unsigned words (`ulong`) without requiring 128-bit `umulh` instructions, each element $a \in [0, p-1]$ is represented in asymmetric 5-limb radix `(26, 26, 26, 26, 23)`:
$$a = a_0 + a_1 2^{26} + a_2 2^{52} + a_3 2^{78} + a_4 2^{104}, \quad 0 \le a_0, a_1, a_2, a_3 < 2^{26},\; 0 \le a_4 < 2^{23}$$
Exploiting the identity $2^{130} \equiv 8 \pmod{M_{127}}$, schoolbook multiplication folds high products directly with factor $8$:
$$c_k = \sum_{i+j=k} a_i b_j + 8 \sum_{i+j=k+5} a_i b_j$$
Wolfram (Receipt 4) and Lean 4 (`limb5_cols_lt_u64`) prove that every column accumulator satisfies:
$$\max_{0 \le k \le 4} c_k \le 85{,}568{,}389{,}430{,}378{,}529 \approx 2^{56.2479} < 2^{64}$$
leaving **`7.75` full bits of overflow headroom** in `u64`. Full reduction (`limb5_mul_exact_mod_m127`) is proved both exact modulo $M_{127}$ and strictly canonical ($< M_{127}$). Multiplicative inversion uses Fermat's Little Theorem $a^{-1} \equiv a^{p-2} \pmod{p}$, where $p - 2 = \text{0x7ffffffffffffffffffffffffffffffd}$ has bit `1` as its sole zero bit among bits `0..126`.

### 3.2 Dual-Mersenne-127 Universal MAC (`DM127-MAC`) & Exact Frame Bounds
Every authenticated `AEGS` envelope consumes `64` fresh one-time pad bytes for Layer-1 authentication: two independent evaluation keys $r_0, r_1 \in \mathbb{F}_{M_{127}}^*$ and two independent one-time masks $s_0, s_1 \in \mathbb{F}_{M_{127}}$ (plus `len(M)` bytes for Vernam OTP encryption).

`dm127_mac_gOut` absorbs **every single wire byte** of the `AEGS` envelope into 15-byte blocks ($120\text{ bits} < 127\text{ bits}$, eliminating block wraparound):
1. **5 blocks:** All 72 bytes of the `AEGS` wire header (`magic[4]`, `ver[1]`, `mode[1]`, `reserved[2]`, `seq[8]`, `padOff[8]`, `adLen[8]`, `ctLen[8]`, `nonce[32]`). *No wire header or nonce field is left unauthenticated.*
2. **$\lceil \mathrm{adLen}/15 \rceil$ blocks:** Associated Data (`AD`).
3. **$\lceil \mathrm{ctLen}/15 \rceil$ blocks:** Ciphertext (`CT`).
4. **2 sentinel blocks:** Domain-separated exact lengths (`adLen || "DM127"`, `ctLen || "AEGIS"`), making framing injective against AD/CT boundary shifts.

Thus the exact polynomial degree per lane is:
$$d_{\mathrm{frame}} = 7 + \lceil \mathrm{adLen}/15 \rceil + \lceil \mathrm{ctLen}/15 \rceil$$
For each lane $\ell \in \{0, 1\}$, `DM127-MAC` computes:
$$T_\ell = \left( s_\ell + \sum_{i=1}^{d_{\mathrm{frame}}} m_i \, r_\ell^{d_{\mathrm{frame}} + 1 - i} \right) \bmod M_{127}$$
and packs `Tag_A = encode16(T_0) || encode16(T_1)` (`32 B`). On decode, `m127_load16_strict` (proved bijective iff canonical in Lean 4 `m127_strict_decode_iff_canonical`) rejects **both** bit-127-set and the non-canonical zero $2^{127}-1$ (`exit 81` + sticky `HALT`).

By Lagrange's theorem over any field (proved from scratch in Lean 4 `AField.poly_roots_le_degree`), any distinct forged envelope produces a non-zero difference polynomial $\Delta(x)$ of degree $\le d_{\mathrm{frame}}$ with at most $d_{\mathrm{frame}}$ roots in $\mathbb{F}_{M_{127}}^*$. Because `cmd_open` latches sticky `HALT` on the **first** failure and never reuses a pad slice, an omniscient $P = NP$ + infinite-quantum adversary receives strictly **$q = 1$** attempt. Under deterministic fixed-width mapping from 16 pad bytes (masking bit 127 and mapping $\{0, M_{127}\} \mapsto 1$, so $\max_v \Pr[r_\ell = v] = 3/2^{127}$), the exact Wolfram-verified unconditional forgery bounds are:

| Frame (`AD` + `CT`) | Exact Degree $d_{\mathrm{frame}}$ | Uniform-$r$ Security $\left(\frac{d}{p-1}\right)^2$ | Conservative Fixed-Pad Security $\left(\frac{3d}{2^{127}}\right)^2$ | Conservative Forgery Probability |
|---|---:|---:|---:|---:|
| Empty (`0 B` + `0 B`) | `7` | **248.39 bits** | **245.22 bits** | $\le 1.523 \times 10^{-74}$ |
| Small (`0 B` + `64 B`) | `12` | **246.83 bits** | **243.66 bits** | $\le 4.477 \times 10^{-74}$ |
| Typical (`0 B` + `4 KiB`) | `281` | **237.73 bits** | **234.56 bits** | $\le 2.455 \times 10^{-71}$ |
| Large (`0 B` + `64 KiB`) | `4,377` | **229.81 bits** | **226.64 bits** | $\le 5.956 \times 10^{-69}$ |
| Maximum (`4 KiB` + `64 KiB`) | `4,651` | **229.63 bits** | **226.46 bits** | $\le 6.725 \times 10^{-69}$ |

Furthermore, for **any single-block 1-bit flip** ($\Delta = \pm 2^b, \; 0 \le b < 127$), Lean 4 (`single_bit_not_dvd_m127` + `dm127_single_block_nonzero`) proves $M_{127} \nmid 2^b$ and $r^k \not\equiv 0 \pmod{M_{127}}$, guaranteeing a **100.000% deterministic catch** independent of $(r_0, r_1)$.

### 3.3 Dual Redundant Horner & Even/Odd Estrin Hardware Fault Trap
Each `DM127-MAC` lane executes **two algebraically distinct evaluators** over the exact same absorbed blocks:
1. **Horner's rule:** $H \leftarrow H \cdot r + m_i \pmod{M_{127}}$
2. **Even/Odd Estrin pairing:** $E_{\text{even}}, E_{\text{odd}}$ updated in strides of $r^2$ and recombined as $E_{\text{even}} \cdot r + E_{\text{odd}} \pmod{M_{127}}$.

Lean 4 (`horner_eq_estrin_mod`) proves both evaluators agree identically on healthy silicon, while `estrin_fault_detected` proves any single-evaluator discrepancy triggers immediate hardware **`trap 8` (`exit 108`)**—verified live by `./bin/omega-aegis-macos fault-probe`.

---

## 4. Layer 2 Specification: `OM-HELIX-1024` (Sovereign Post-Quantum Sponge)

`OM-HELIX-1024` is a clean-sheet 1,024-bit permutation (`16 × u64` state, rate $r = 256\text{ b} = 32\text{ B}$, capacity $c = 768\text{ b} = 96\text{ B}$, `24` rounds) engineered to eliminate lookup-table cache timing channels and share zero structure with SHA-2, SHA-3, or AES.

### 4.1 Round Structure (`om/30_helix1024.om`)
1. **Nothing-Up-My-Sleeve Round Constants:** `16` IV words (`k = 1..16`) and `48` round constants (`k = 17..64`, 2 per round) derived verbatim in Wolfram via $\lfloor 2^{64} \cdot \mathrm{frac}(p_k^{1/5}) \rfloor$ (distinct from SHA-2's square/cube roots), injected into lanes `0, 5, 10, 15` (`xor rc0`, `add rc1`, `xor rotl(rc0, 19)`, `add rotl(rc1, 37)`).
2. **Quarter-Mix `hx_qmix(a, b, c, d)`** applied to 4 parallel strands `(0,1,2,3)..(12,13,14,15)` then 4 cross-strand diagonals `(0,5,10,15)..(12,1,6,11)`:
   $$a \leftarrow a + b + 2ab \pmod{2^{64}}, \quad d \leftarrow \mathrm{rotr}(d \oplus a, 32)$$
   $$c \leftarrow c + d + 2cd \pmod{2^{64}}, \quad b \leftarrow \mathrm{rotr}(b \oplus c, 24)$$
   $$a \leftarrow a + b,\; a \leftarrow a \oplus (a \gg 17), \quad d \leftarrow \mathrm{rotr}(d \oplus a, 16)$$
   $$c \leftarrow c + d,\; c \leftarrow c \oplus (c \gg 29), \quad b \leftarrow \mathrm{rotr}(b \oplus c, 63)$$
   The odd-group bilinear law $a \odot b = a + b + 2ab \pmod{2^{64}}$ satisfies $(1 + 2a)(1 + 2b) = 1 + 2(a \odot b)$ and is bijective in $a$ for every fixed $b$ (proved via Hensel/Newton inverse in Lean 4 `odd_group_bijective`). Combined with bijective xorshifts (`xorshift17_bijective`, `xorshift29_bijective`), every quarter-mix is strictly bijective.
3. **Cross-Strand Quadratic Toffoli Involution (`toffoli_involutive`):**
   $$s_0 \oplus= s_5 \wedge s_{10}, \quad s_4 \oplus= s_9 \wedge s_{14}, \quad s_8 \oplus= s_{13} \wedge s_2, \quad s_{12} \oplus= s_1 \wedge s_6$$
4. **Cyclic Lane Twist:** $s'_i = s_{(i+5) \bmod 16}$ ($\gcd(5, 16) = 1$).

Exact 1,024-bit bijectivity of every round is machine-checked in Lean 4 (`helix1024_round_bijective`) and validated empirically across **`500 / 500`** random inverse-round trials.

### 4.2 Strict Avalanche Diffusion & Honest Quantum Security Widths
Across 256 random trials × 1,024 input bit flips (`tests/verify_aegis.py`), `OM-HELIX-1024` achieves near-ideal `50.000%` Strict Avalanche diffusion by Round 2:
- **Round 1:** `49.842%` · **Round 2:** `49.989%` · **Round 3:** `50.007%` · **Round 4:** `49.950%` · **Round 6:** `50.052%` · **Round 12:** `49.921%` · **Round 24:** **`49.935%`** (per-bit min `39.06%`, max `60.55%`, within normal 256-trial binomial spread).

Generic quantum security of any sponge output of width $n$ with capacity $c = 768$ is strictly bounded by $\min(n, c)$ (Wolfram Receipt 5 & Receipt 9):

| Primitive | Output Width $n$ | Classical Collision | Quantum Grover Preimage / Key | Quantum BHT Collision (QRAM) | Quantum CNS Collision (Non-QRAM) |
|---|---:|---:|---:|---:|---:|
| **`hx_hash512` / `hx_state_mac512`** | `512` b | `256` b | `256` b | `170.67` b | `204.8` b |
| **Envelope `Tag_B` (`hx_mac256_gOut`)** | `256` b (`512` b key) | `128` b (`256` b online forgery) | `128` b tag / `256` b key | `85.33` b | — |
| **Extended XOF (`≥ 768` b squeeze)** | `≥ 768` b | `384` b | `384` b | `256` b | `307.2` b |

> [!CAUTION]
> **Cryptanalysis Disclosure:** `OM-HELIX-1024` is a novel permutation that has **not yet undergone multi-year independent third-party differential, linear, boomerang, or algebraic cryptanalysis**. Never rely on standalone `pq` mode for high-assurance secrets; default **`cascade`** mode pairs Layer 2 with unconditional Layer 1 so security holds even if `OM-HELIX-1024` were completely broken.

---

## 5. Layer 3 Specification: `HALT-SEAL` Fail-Stop Wire & State Protocol

### 5.1 Wire Formats
- **Envelope (`AEGS`, `72 + adLen + ctLen + 64` B):**
  - `[0..4)` Magic `"AEGS"` · `[4]` Version `1` · `[5]` Mode (`1=it`, `2=cascade`, `3=pq`) · `[6..8)` Reserved (`0, 0`)
  - `[8..16)` Monotonic `seq` (`le64`) · `[16..24)` `padOff` (`le64`) · `[24..32)` `adLen` (`le64`) · `[32..40)` `ctLen` (`le64`)
  - `[40..72)` Wire `nonce[32]` · `[72..72+adLen)` `AD` · `[72+adLen..72+adLen+ctLen)` `CT`
  - Tail `64 B`: `Tag_A[32]` (`DM127-MAC`) `||` `Tag_B[32]` (`OM-HELIX-1024` MAC); unused slot in single-layer modes strictly checked all-zero.
- **Persistent State (`AGST` `vault.state`, `160 B`):**
  - `[0..4)` `"AGST"` · `[4]` Ver `1` · `[5]` Sticky `HALT` latch (`0=ARMED`, `1=HALTED`) · `[6]` Policy (`0=IT_REQUIRED`, blocking `pq` wire downgrade) · `[7]` Reserved (`0`)
  - `[8..16)` `seq` · `[16..24)` `padCursor` · `[24..32)` `padTotal` · `[32..96)` Reserved (`0`) · `[96..160)` `512`-bit `OM-HELIX-1024` state MAC.

### 5.2 Hardened Fail-Stop Invariants
1. **State-Before-Output Commit (`om/60_cli.om`):** Both `cmd_seal` and `cmd_open` persist updated `seq` and `padCursor` to `vault.state` **before** emitting any ciphertext or plaintext byte. On I/O error (e.g., read-only state file), `0` bytes are written, preventing two-time-pad reuse.
2. **Sequence & Policy Enforcement:** `curSeq == u64::MAX` latches `HALT` (`exit 79`, `seq_u64_step_strict_mono`). Default `IT_REQUIRED` policy blocks `pq` wire downgrade in both `cmd_seal` and `cmd_open`, latching sticky `HALT` (`exit 77` → subsequent calls `exit 78`).
3. **Full Secret Scrubbing:** All global secret slabs (`gKey`, `gNonce`, `gTagA`, `gTagB`, `gTmp64`, `gTmp32`, `gMsg`, `gPad`, `gState`, `gAd`, `gOut`, `gFileBuf`, `dm*`, `hx*`, `sh*`) are explicitly zeroed prior to `scrub 512` and process exit under ARM64 `dit 1`.

---

## 6. Formal Verification in Lean 4 (24 Theorems, Zero Mathlib)

[docs/proofs/OmegaAegisProof.lean](https://github.com/drakestapleton/omega-aegis/blob/main/docs/proofs/OmegaAegisProof.lean) (`sha256: 042a6e4ad905478f19a8efad12660834b90aa88a066ccd8934e48d13ab7e88c7`) compiles with standalone **Lean 4.36.0** in **`8.682s`** with **`0` errors, `0` warnings, `0 sorry`, and `0 native_decide`**:

| Domain | Verified Lean 4 Theorems | Axiom Footprint | Linked OM-2 Module |
|---|---|---|---|
| **Shannon OTP Secrecy** | `otp_bijective`, `otp_unique_key` | `[propext, Quot.sound]` | `om/50_aegis_vault.om` |
| **Unconditional MAC & Lagrange Root Bound** | `dm127_single_block_nonzero`, `single_bit_not_dvd_m127`, `AField.poly_roots_le_degree` | `[propext, Classical.choice, Quot.sound]` | `om/20_dm127_mac.om` |
| **Shamir Perfect Secrecy** | `AField.shamir_t2_perfect_secrecy` | **Axiom-free** | `om/40_shamir.om` |
| **Redundant Horner = Estrin Fault Trap** | `horner_eq_estrin_mod`, `estrin_fault_detected` | **Axiom-free** / `[propext, Quot.sound]` | `om/20_dm127_mac.om` |
| **5-Limb $M_{127}$ Exactness & Primality** | `limb5_cols_lt_u64`, `limb5_mul_exact_mod_m127`, `m127_strict_decode_iff_canonical`, `m127_lucas_lehmer_zero` | `[propext, Classical.choice, Quot.sound]` | `om/10_m127_field.om` |
| **`OM-HELIX-1024` Exact Bijectivity** | `odd_group_bijective`, `xorshift17_bijective`, `xorshift29_bijective`, `toffoli_involutive`, `helix1024_round_bijective` | `[propext, Quot.sound]` | `om/30_helix1024.om` |
| **Fail-Stop Vault Safety & Non-Vacuity** | `halt_latch_absorbing`, `pad_disjoint_monotonic`, `halted_trace_never_releases`, `broken_vault_leaks_after_tamper` (negative control), `policy_it_required_blocks_pq`, `seq_u64_step_strict_mono`, `parse_dec_u63_step_safe` | `[propext]` .. `[propext, Classical.choice, Quot.sound]` | `om/50_aegis_vault.om`, `om/60_cli.om`, `om/00_common.om` |

*Model-to-binary scope caveat:* Lean 4 verifies the mathematical model, not the `omc` compiler binary itself. Implementation parity between `om/*.om`, compiled ARM64 machine code, and the mathematical specification is verified independently against clean-room [tests/aegis_ref.py](https://github.com/drakestapleton/omega-aegis/blob/main/tests/aegis_ref.py) on both Apple Silicon and DGX Spark.

---

## 7. Hardware Verification & Measured Performance

### 7.1 Exhaustive 5,432-Bit Tamper Torture (`tests/verify_aegis.py`)
Verified identically on Apple Silicon (`bin/omega-aegis-macos`, `21.23s`) and DGX Spark (`omega-aegis-linux` `CPU 7`, `20.37s`):
- **`CASCADE` Envelope (173 B):** **`1,384 / 1,384`** bits caught · **`0` B leaked** · `100%` sticky HALT
- **`IT-ONLY` Envelope (173 B):** **`1,384 / 1,384`** bits caught · **`0` B leaked** · `100%` sticky HALT
- **`PQ-SPONGE` Envelope (173 B):** **`1,384 / 1,384`** bits caught · **`0` B leaked** · `100%` sticky HALT
- **`vault.state` (160 B):** **`1,280 / 1,280`** bits caught · **`0` B leaked**
- **Regression Suite:** Replay (`79`), sticky HALT (`78`), pad reuse (`79`), pad exhaust (`80`), 4× non-canonical `M127` tags (`81`), downgrade open (`77`) & seal latch (`77→78`), read-only state no-2TP (`3`), `seq = u64::MAX` (`79`), corrupt `padCursor` (`77`), 5× `parseDecU64` overflow/trap5 (`2`), 4× non-zero AD (`1..4096 B`) + AD/CT shift, 10/10 self-binary + 5/5 manifest patches, Shamir `C(5,3)` & `(16,16)` + mismatched-$n$ refusal — **ALL PASS**.

### 7.2 Native Scalar Performance Under ARM64 `dit 1` (Zero C / Zero SIMD)
Converted via Wolfram (Receipt 9) from post-hardening `bench_raw` receipts:

| Benchmark | Apple Silicon (`133,232 B` = `130.11 KiB`) | DGX Spark Cortex-X925 `CPU 7` (`96,892 B` = `94.62 KiB` ELF) |
|---|---:|---:|
| **`OM-HELIX-1024` 512-bit Hash (64 KiB)** | `16.56 MB/s` (`60.40 ns/B`, `3.958 ms`) | **`30.22 MB/s`** (`33.09 ns/B`, `2.169 ms`) |
| **`DM127-MAC` 64 KiB (2 lanes × Horner+Estrin = 4× evals)** | `41.04 MB/s` (`24.37 ns/B`, `1.597 ms`) | **`46.58 MB/s`** (`21.47 ns/B`, `1.407 ms`) |
| **Full `CASCADE` AEAD (4 KiB: OTP + Helix + Dual DM127 + Tag_B)** | `7.85 MB/s` (`521.98 µs`) | **`11.06 MB/s`** (`370.49 µs`) |

---

## 8. Verify It Yourself Today (Any External Machine)

Anyone with Lean 4 (and optionally Python 3 / `omc`) can reproduce the formal proofs and test suite offline in under 30 seconds:

```sh
# 1. Clone from Interplane (primary) or GitHub (mirror)
git clone https://interplane.io/drakestapleton/omega-aegis.git
# or: git clone https://github.com/drakestapleton/omega-aegis.git
cd omega-aegis

# 2. Verify every committed source, proof, and receipt SHA-256
shasum -a 256 -c docs/evidence/SHA256SUMS.txt

# 3. Run the 24-theorem, zero-Mathlib Lean 4 kernel proof directly (~9s)
lean docs/proofs/OmegaAegisProof.lean

# 4. Run the full 7-suite native & 5,432-bit exhaustive tamper verification (macOS ARM64 or Linux AArch64)
sh scripts/build.sh
python3 tests/verify_aegis.py
```

---

## 9. Explicit Limitations & Roadmap ("What Is NOT Built Yet")

1. **Physical TRNG Pad Source:** `padgen` currently draws from `/dev/urandom` (an OS CSPRNG). True post-$P=NP$ operation requires feeding pads generated by a physical hardware TRNG (such as DGX Spark's unprivileged `/dev/tpmrm0` `tpm-rng-0` + `smccc_trng` hardware TRNGs paired with TPM 2.0 NV monotonic counters, or an optical QRNG).
2. **Independent Third-Party Cryptanalysis of `OM-HELIX-1024`:** Not yet performed; use default `cascade` or `it` mode for provable security.
3. **Atomic Crash-Availability of `vault.state`:** `writeFileAll` currently writes `vault.state` in-place (`O_TRUNC` + `fsync`). A mid-write power cut fails safely closed (`exit 77`, zero plaintext/ciphertext leaked because state commits before output), but switching to temp-file + atomic `renames` is needed for power-loss availability.
4. **Hardware Power/EM Side Channels & Streaming Framing:** Software runs under ARM64 `dit 1` + `scrub 512`, but physical power/EM side-channel measurements on bare silicon are `NOT_RUN`, CLI `--ad` flag exposure for `cmd_seal` is pending, and payloads are currently statically capped at `64 KiB` (zero-heap design).
5. **Open-Internet Stateless PQ Signatures (`OM-SPHINX`):** Designed and Wolfram-sized (`20.9–62.7 KB` Hypertree+FORS over `OM-HELIX-1024`) for future public-key authentication without stateful XMSS leaf-reuse hazards; not yet implemented in `om/`.

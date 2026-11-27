# Wolfram Mathematical Verification Receipts (`math-check`)

Every mathematical constant, primality check, limb overflow bound, and security bound used in `omega-aegis` was computed and verified via the hosted Wolfram MCP (`WolframLanguageEvaluator` / `WolframAlpha`).

---

## Receipt 1: Session Capability Check (`wolfram-math` Verification)
- **Query 1 (`WolframLanguageEvaluator`):** `Integrate[x^2, {x, 0, 1}]`
  - **Reply:** `1/3`
- **Query 2 (`WolframAlpha`):** `sqrt(27)/2`
  - **Reply:** `(3 sqrt(3))/2` (`2.5980762113533159402911695122588085504142078807155709420837104691...`)

---

## Receipt 2: Mersenne Prime `M127 = 2^127 - 1` & Dual-Lane Unconditional Forgery Bounds
- **Query (`WolframLanguageEvaluator`):**
  ```wl
  Module[{p = 2^127 - 1, lens = {64, 4096, 65536, 1048576}},
    {
      "PrimeQ" -> PrimeQ[p],
      "p_dec" -> p,
      "p_hex" -> BaseForm[p, 16],
      "2^130 mod p" -> Mod[2^130, p],
      "2^127 mod p" -> Mod[2^127, p],
      "bounds" -> Table[
        Module[{L = Ceiling[n/15], d, eps1, eps2},
          d = L + 1;
          eps1 = d/(p - 1);
          eps2 = eps1^2;
          <|"bytes" -> n, "blocks_L" -> L, "deg_d" -> d,
            "single_bits" -> N[-Log2[eps1], 6],
            "dual_bits" -> N[-Log2[eps2], 6],
            "dual_sci" -> N[eps2, 4]|>
        ], {n, lens}]
    }
  ]
  ```
- **Reply:**
  - `PrimeQ[2^127 - 1]` → `True`
  - `p_dec` → `170141183460469231731687303715884105727` (`0x7fffffffffffffffffffffffffffffff`)
  - `2^130 mod p` → `8`
  - `2^127 mod p` → `1`
  - Exact uniform-$r \in \mathbb{F}_{M_{127}}^*$ forgery bounds (survives $P = NP$ + unlimited quantum compute):
    | Message Size | 15-Byte Blocks $L$ | Degree $d = L + 1$ | Single-Lane Security | Dual-Lane Security | Dual-Lane Forgery Bound |
    |---:|---:|---:|---:|---:|---:|
    | 64 B | 5 | 6 | 124.42 bits | **248.83 bits** | $\le 1.244 \times 10^{-75}$ |
    | 4 KiB | 274 | 275 | 118.90 bits | **237.79 bits** | $\le 2.612 \times 10^{-72}$ |
    | 64 KiB | 4,370 | 4,371 | 114.91 bits | **229.81 bits** | $\le 6.600 \times 10^{-70}$ |
    | 1 MiB | 69,906 | 69,907 | 110.91 bits | **221.81 bits** | $\le 1.688 \times 10^{-67}$ |

---

## Receipt 3: Fermat Inversion Exponent & Fixed-Size Pad Mapping Conservative Bound
- **Query (`WolframLanguageEvaluator`):**
  ```wl
  Module[{p = 2^127 - 1},
    {IntegerString[p - 2, 16],
     Position[Reverse[IntegerDigits[p - 2, 2]], 0] - 1,
     N[-Log2[(3*6/2^127)^2], 6],
     N[-Log2[(3*4371/2^127)^2], 6],
     N[-Log2[(3*69907/2^127)^2], 6]}]
  ```
- **Reply:**
  - `p - 2` hex: `7ffffffffffffffffffffffffffffffd`
  - Zero bit positions from LSB: `{{1}}` (every bit `0..126` is `1` except bit `1`, which is `0`)
  - Conservative dual-lane bound when deriving $r \in \mathbb{F}_{M_{127}}^*$ deterministically from 16 uniform pad bytes (masking bit 127 and mapping `0` or `p` to `1`, so $\max_v \Pr[r = v] = 3/2^{127}$):
    - 64 B ($d = 6$): **245.66 bits**
    - 64 KiB ($d = 4,371$): **226.64 bits**
    - 1 MiB ($d = 69,907$): **218.64 bits**
- **Envelope Block-Count & Single-Attempt ($q = 1$) Audit Note:**
  - Receipts 2–3 evaluated $d = \lceil n/15 \rceil + 1$ for a bare payload plus one length block. In `om/20_dm127_mac.om` (`dm127_mac_gOut`), each `AEGS` envelope actually absorbs **5** blocks for the 72-byte header (`ceil(72/15)`), $\lceil \mathrm{adLen}/15 \rceil$ blocks for AD, $\lceil \mathrm{ctLen}/15 \rceil$ blocks for CT, and **2** domain/length sentinel blocks, so the exact polynomial degree is $d_{\mathrm{frame}} = 7 + \lceil \mathrm{adLen}/15 \rceil + \lceil \mathrm{ctLen}/15 \rceil$:
    - Minimum frame (`adLen = 0, ctLen = 0`): $d_{\mathrm{frame}} = 7$ (vs $d = 6$ in Receipt 3; exact conservative forgery probability $\le (3 \cdot 7 / 2^{127})^2$).
    - 64 B plaintext (`adLen = 0, ctLen = 64`): $d_{\mathrm{frame}} = 12$ (exact factor $2\times$ higher degree than $d = 6$, i.e. exactly 2 bits below Receipt 3's 245.66-bit conservative / 248.83-bit uniform figures).
    - Maximum `omega-aegis` frame (`adLen = 4,096, ctLen = 65,536`): $d_{\mathrm{frame}} = 5 + 274 + 4,370 + 2 = 4,651$ (exact conservative forgery probability $\le (3 \cdot 4651 / 2^{127})^2$, strictly stronger than Receipt 3's 1 MiB bound of 218.64 bits and within $< 1$ bit of Receipt 3's 64 KiB bound of 226.64 bits since $4651 < 2 \cdot 4371$).
  - Because `cmd_open` latches sticky `HALT` on the **first** failed verification attempt and advances `pad_cursor` monotonically (never reusing a pad slice), an adaptive attacker gets strictly $q = 1$ forgery attempt per pad slice, preserving the single-attempt bound.

---

## Receipt 4: 5-Limb `(26, 26, 26, 26, 23)` Multiplication Overflow Headroom in `u64`
- **Query (`WolframLanguageEvaluator`):**
  ```wl
  Module[{m26 = 2^26 - 1, m23 = 2^23 - 1, c0, c1, c2, c3, c4, k1, k2, k3, k4, wrap, c0b, c1b},
    c0 = m26*m26 + 8*(m26*m23 + m26*m26 + m26*m26 + m23*m26);
    c1 = m26*m26 + m26*m26 + 8*(m26*m23 + m26*m26 + m23*m26);
    c2 = 3*m26*m26 + 8*(m26*m23 + m23*m26);
    c3 = 4*m26*m26 + 8*(m23*m23);
    c4 = 2*m26*m23 + 3*m26*m26;
    k1 = Floor[c0 / 2^26];
    k2 = Floor[(c1 + k1) / 2^26];
    k3 = Floor[(c2 + k2) / 2^26];
    k4 = Floor[(c3 + k3) / 2^26];
    wrap = Floor[(c4 + k4) / 2^23];
    c0b = (2^26 - 1) + wrap;
    c1b = (2^26 - 1) + Floor[c0b / 2^26];
    {"max_cols" -> {c0, c1, c2, c3, c4}, "max_col_bits" -> N[Log2[Max[{c0, c1, c2, c3, c4}]], 6],
     "fits_u64" -> (Max[{c0, c1, c2, c3, c4}] < 2^64), "c1_plus_k1_bits" -> N[Log2[c1 + k1], 6],
     "c4_plus_k4_bits" -> N[Log2[c4 + k4], 6], "max_wrap" -> wrap, "max_wrap_bits" -> N[Log2[wrap], 6],
     "c0b_carry" -> Floor[c0b / 2^26], "c1b_carry" -> Floor[c1b / 2^26]}
  ]
  ```
- **Reply:**
  - `max_cols` → `{85568389430378529, 54043192978309146, 22517996526239763, 18577347791814668, 14636698235305989}`
  - `max_col_bits` → `56.2479` bits (`fits_u64 -> True`, `7.75` bits below `2^64`)
  - `c1_plus_k1_bits` → `55.5850` bits
  - `c4_plus_k4_bits` → `53.7004` bits
  - `max_wrap` → `1744830430` (`30.7004` bits)
  - `c0b_carry` → `26`, `c1b_carry` → `1`

---

## Receipt 5: `OM-HELIX-1024` Sponge Post-Quantum Security Bounds & Bijection Sanity
- **Query 1 (`WolframLanguageEvaluator`):**
  ```wl
  Module[{b = 1024, r = 256, c = 768},
    {"rate_bits" -> r, "cap_bits" -> c, "classical_collision_bits" -> c/2,
     "quantum_collision_bht_cns_bits" -> c/3, "quantum_preimage_grover_bits" -> c/2,
     "grover_512key_bits" -> 512/2, "grover_256key_bits" -> 256/2}]
  ```
- **Reply:**
  - `rate_bits` = `256`, `cap_bits` = `768`
  - `classical_collision_bits` = `384` *(capacity ceiling $c/2$ only; see audit note below)*
  - `quantum_collision_bht_cns_bits` = `256` *(capacity ceiling $c/3$ only; see audit note below)*
  - `quantum_preimage_grover_bits` = `384` *(capacity ceiling $c/2$ only; see audit note below)*
  - `grover_512key_bits` = `256` (vs `128` for 256-bit key)
- **Security-Width Audit Note (exact rational reductions for actual output lengths $n < c$):**
  - The Wolfram query above evaluated raw sponge-capacity ceilings ($c/2 = 384$, $c/3 = 256$), which apply only when squeezing $n \ge 768$ bits (XOF). For actual finite-width outputs $n < c = 768$, generic bounds are capped by $\min(n, c)$:
    - **512-bit hash & 512-bit keyed MACs (`hx_hash512_*`, `hx_state_mac512`, `hx_file_mac512`, $n = 512$, $c = 768$):**
      - Classical collision: $\min(n, c)/2 = 512/2 = \mathbf{256\text{ bits}}$
      - Quantum Grover preimage: $\min(n, c)/2 = 512/2 = \mathbf{256\text{ bits}}$
      - Quantum BHT collision: $\min(n, c)/3 = 512/3 = 170 + 2/3 \approx \mathbf{170.6\text{ bits}}$
    - **256-bit envelope `Tag_B` (`hx_mac256_gOut`, $n = 256$, $c = 768$, 512-bit key):**
      - Classical online single-frame forgery: $\mathbf{256\text{ bits}}$; classical tag collision: $\min(256, 768)/2 = \mathbf{128\text{ bits}}$
      - Quantum Grover tag search: $\min(256, 768)/2 = \mathbf{128\text{ bits}}$; quantum BHT tag collision: $\min(256, 768)/3 = 256/3 = 85 + 1/3 \approx \mathbf{85.3\text{ bits}}$; quantum Grover key recovery: $512/2 = \mathbf{256\text{ bits}}$
    - **256-bit unkeyed Shamir share seal (`sh_seal_share`, $n = 256$, $c = 768$):**
      - Unkeyed integrity checksum ($\min(256, 768)/2 = 128$-bit classical collision / Grover preimage; $\min(256, 768)/3 \approx 85.3$-bit BHT collision); detects accidental bit-flips, not adversarial recomputation.
- **Query 2 (`WolframLanguageEvaluator`):**
  ```wl
  Module[{a, b},
    {"odd_group_id" -> Expand[(1 + 2*a)*(1 + 2*b) - (1 + 2*(a + b + 2*a*b))],
     "test_bijection_mod_256" -> Length[Union[Table[Mod[a + 73 + 2*a*73, 256], {a, 0, 255}]]] == 256,
     "test_quad_tfunc_mod_256" -> Length[Union[Table[Mod[a + 2*a^2, 256], {a, 0, 255}]]] == 256,
     "test_xorshift_mod_256" -> Length[Union[Table[BitXor[a, BitShiftRight[a, 3]], {a, 0, 255}]]] == 256}]
  ```
- **Reply:**
  - `odd_group_id` → `0`
  - `test_bijection_mod_256` → `True`
  - `test_quad_tfunc_mod_256` → `True`
  - `test_xorshift_mod_256` → `True`

---

## Receipt 6: Nothing-Up-My-Sleeve Fifth-Root-of-Prime Constants (`OM-HELIX-1024`)
- **Query (`WolframLanguageEvaluator`):**
  ```wl
  Table[IntegerString[Floor[2^64 * FractionalPart[Prime[k]^(1/5)]], 16, 16], {k, 1, 64}]
  ```
- **Reply (Zero overlap with SHA-2 $\sqrt{p_k}$ or $p_k^{1/3}$):**
  - **IV[0..15] (`k = 1..16`, primes `2..53`):**
    `2611186bae67496a`, `3ee8390d43955aec`, `6135f68d4c0cbb6f`, `79cc45195cf5b7a4`,
    `9d8a7a877bf94ab1`, `ab9750f40485ef65`, `c328bcae5c6ed363`, `cd4ec427c55bb231`,
    `df469d1fbec4ad12`, `f604b088ed546037`, `fcc25d1b4ab3d2c2`, `0f15a6f71eca28c6`,
    `1a04960a67eac257`, `1f2ad772afdeb38e`, `28ea9ea1729afc53`, `365d0446c226dfea`
  - **RC[0..47] (`k = 17..64`, primes `59..311`, 24 rounds × 2 constants):**
    `42a47e4d760c6775`, `46836f3ed7cde648`, `518bf75164f562a9`, `58786ef6213fa0f5`,
    `5bd0de21dd3454f6`, `656e36ec5e9b8673`, `6b853653315b0681`, `743a9e7509493fb4`,
    `7f233469f8a896b5`, `8452eb053cc3bd7e`, `86db0f3bfa5c695d`, `8bcdb563d00b36c8`,
    `8e38e0e4180ccee1`, `92f47092b35c0163`, `a287750ac0e0f50b`, `a6b9c0575af3d994`,
    `acd50167b0cfa197`, `aed1eab5197f3f7e`, `b86dfa023654cbe9`, `ba4a0c22592c792d`,
    `bfc09e03dc06a34d`, `c50d0fa7d2404031`, `c87f52fd3a26ac87`, `cd8b89d1dcc5913e`,
    `d27461d97b7ab32f`, `d40fd701a24fc27b`, `dbe4323469a6010c`, `dd6af2d852827379`,
    `e06ed5aca4bb1d45`, `e1ec15cdc96c5a26`, `ea9d53f53cc0adb9`, `f2eb85e1c9f4bbba`,
    `f59be8be11b58618`, `f6f0782f6a50748f`, `f9928368d43de66d`, `fd746d2a45589635`,
    `febb4b6fea6a21a6`, `04fdd1ecf7ca2d6a`, `08a6f81fbc73857f`, `0c3ec688de307dfe`,
    `0fc5f1da891215c9`, `10ef6b6e2cb4ee33`, `14616dd7551007ea`, `16a4fafbad6d1361`,
    `17c448da7a4c1cf3`, `1d48e93e3f2d169b`, `24c3282f927eb839`, `26d93d0a034652fa`

---

## Receipt 7: Measured Native Benchmark Throughput & Latency Conversions (`math-check`)
- **Query (`WolframLanguageEvaluator`):**
  ```wl
  Module[{mb = 10^6,
    macHx = 3114341, macDm = 1678885, macCas = 527968,
    spkHx = 2167142, spkDm = 1411410, spkCas = 371022},
    {"mac_hx_MBs" -> N[(65536 / (macHx / 10^9)) / mb, 5],
     "mac_hx_nsB" -> N[macHx / 65536, 5],
     "mac_hx_ms" -> N[macHx / 10^6, 4],
     "mac_dm_MBs" -> N[(65536 / (macDm / 10^9)) / mb, 5],
     "mac_dm_nsB" -> N[macDm / 65536, 5],
     "mac_dm_ms" -> N[macDm / 10^6, 4],
     "mac_cas_MBs" -> N[(4096 / (macCas / 10^9)) / mb, 5],
     "mac_cas_us" -> N[macCas / 1000, 5],
     "spk_hx_MBs" -> N[(65536 / (spkHx / 10^9)) / mb, 5],
     "spk_hx_nsB" -> N[spkHx / 65536, 5],
     "spk_hx_ms" -> N[spkHx / 10^6, 4],
     "spk_dm_MBs" -> N[(65536 / (spkDm / 10^9)) / mb, 5],
     "spk_dm_nsB" -> N[spkDm / 65536, 5],
     "spk_dm_ms" -> N[spkDm / 10^6, 4],
     "spk_cas_MBs" -> N[(4096 / (spkCas / 10^9)) / mb, 5],
     "spk_cas_us" -> N[spkCas / 1000, 5],
     "mac_kib" -> N[133232 / 1024, 5],
     "spk_kib" -> N[94524 / 1024, 5]}]
  ```
- **Reply (initial baseline `dca1c98` prior to policy-guard & fail-closed hardening; see `docs/evidence/verification_results.json` and `docs/evidence/spark_verification_results.json` for current post-hardening `bench_raw` nanosecond receipts):**
  - MacBook Apple Silicon (`a64macos`, `133,232 B` = `130.11 KiB`):
    - `OM-HELIX-1024` 64 KiB hash: `21.043 MB/s` (`47.521 ns/B`, `3.114 ms`, `3,114,341 ns`)
    - `DM127-MAC` 64 KiB (2 lanes × Horner + Estrin = 4× evals): `39.035 MB/s` (`25.618 ns/B`, `1.679 ms`, `1,678,885 ns`)
    - `CASCADE` 4 KiB full AEAD: `7.7580 MB/s` (`527.97 µs`, `527,968 ns`)
  - DGX Spark Grace Cortex-X925 `CPU 7` (`a64linux`, `94,524 B` = `92.309 KiB` static ELF):
    - `OM-HELIX-1024` 64 KiB hash: `30.241 MB/s` (`33.068 ns/B`, `2.167 ms`, `2,167,142 ns`)
    - `DM127-MAC` 64 KiB (2 lanes × Horner + Estrin = 4× evals): `46.433 MB/s` (`21.536 ns/B`, `1.411 ms`, `1,411,410 ns`)
    - `CASCADE` 4 KiB full AEAD: `11.040 MB/s` (`371.02 µs`, `371,022 ns`)

---

## Receipt 8: Lucas-Lehmer Primality Sequence for `M127 = 2^127 - 1`
- **Query (`WolframLanguageEvaluator`):**
  ```wl
  Module[{m = 2^127 - 1, seq},
    seq = NestList[Mod[#^2 - 2, m] &, 4, 125];
    {"len" -> Length[seq], "first5" -> Take[seq, 5], "last3" -> Take[seq, -3], "is_zero" -> (Last[seq] == 0)}]
  ```
- **Reply:**
  - `len` = `126`, `first5` = `{4, 14, 194, 37634, 1416317954}`, `last3` = `{87676307088191859152273331489412200665, 18446744073709551616, 0}`, `is_zero` = `True` (exact 126-element certificate also kernel-checked in Lean 4!).

---

## Receipt 9: Exact `AEGS` Frame Degree Forgery Bounds & Post-Hardening Benchmark Conversions (`math-check`)
- **Query (`WolframLanguageEvaluator`):** Evaluated exact $d_{\mathrm{frame}} = 7 + \lceil \mathrm{adLen}/15 \rceil + \lceil \mathrm{ctLen}/15 \rceil$ dual-lane bounds for `(0,0)`, `(0,64)`, `(0,4096)`, `(0,65536)`, `(4096,65536)`, post-hardening `552e3c5` MacBook (`3958286`, `1597052`, `521976` ns; `133232 B`) & DGX Spark (`2168815`, `1406837`, `370490` ns; `96892 B`) throughputs, exact `Min[n, c]` sponge bounds, and 1 TB / 1 GiB pad capacities.
- **Reply:**
  - Exact `AEGS` frame forgery bounds ($q = 1$, unconditional):
    - `(0, 0)` ($d = 7$): `248.385` bits uniform ($\le 1.693 \times 10^{-75}$), `245.215` bits conservative ($\le 1.523 \times 10^{-74}$)
    - `(0, 64)` ($d = 12$): `246.830` bits uniform ($\le 4.974 \times 10^{-75}$), `243.660` bits conservative ($\le 4.477 \times 10^{-74}$)
    - `(0, 4096)` ($d = 281$): `237.731` bits uniform ($\le 2.728 \times 10^{-72}$), `234.561` bits conservative ($\le 2.455 \times 10^{-71}$)
    - `(0, 65536)` ($d = 4,377$): `229.809` bits uniform ($\le 6.618 \times 10^{-70}$), `226.639` bits conservative ($\le 5.956 \times 10^{-69}$)
    - `(4096, 65536)` ($d = 4,651$): `229.633` bits uniform ($\le 7.473 \times 10^{-70}$), `226.463` bits conservative ($\le 6.725 \times 10^{-69}$)
  - Post-hardening native benchmarks:
    - MacBook Apple Silicon (`130.11 KiB`): `OM-HELIX-1024` 64 KiB `16.557 MB/s` (`60.399 ns/B`, `3.958 ms`); `DM127-MAC` 64 KiB `41.036 MB/s` (`24.369 ns/B`, `1.597 ms`); `CASCADE` 4 KiB `7.8471 MB/s` (`521.98 µs`).
    - DGX Spark Cortex-X925 `CPU 7` (`94.621 KiB`): `OM-HELIX-1024` 64 KiB `30.217 MB/s` (`33.093 ns/B`, `2.169 ms`); `DM127-MAC` 64 KiB `46.584 MB/s` (`21.467 ns/B`, `1.407 ms`); `CASCADE` 4 KiB `11.056 MB/s` (`370.49 µs`).
  - Pad capacities: `240,384,615` 4 KiB messages per 1 TB (`10^12 B`); `8,388,608` 64 B messages per 1 GiB (`2^30 B`).


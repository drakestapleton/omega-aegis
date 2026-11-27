#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Exhaustive verification, adversarial 1-bit tamper torture, fault-injection,
Shamir threshold, binary anti-patch, and SAC cryptanalysis suite for omega-aegis.
"""
import itertools
import json
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import aegis_ref as ref

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.environ.get("AEGIS_BIN", os.path.join(ROOT, "bin", "omega-aegis-macos"))

def run_bin(*args):
    return subprocess.run([BIN, *args], capture_output=True)

def inv_odd64(u: int) -> int:
    m = ref.U64_MASK
    x = u & m
    for _ in range(5):
        x = (x * ((2 - ((u * x) & m)) & m)) & m
    return x

def inv_xorshift(y: int, k: int) -> int:
    m = ref.U64_MASK
    x = y & m
    shift = k
    while shift < 64:
        x = (x ^ (x >> shift)) & m
        shift *= 2
    return x

def inv_hx_qmix(s: list[int], i0: int, i1: int, i2: int, i3: int) -> None:
    m = ref.U64_MASK
    a2, b2, c2, d2 = s[i0], s[i1], s[i2], s[i3]
    b1 = ref.rotl64(b2, 63) ^ c2
    c1 = (inv_xorshift(c2, 29) - d2) & m
    d1 = ref.rotl64(d2, 16) ^ a2
    a1 = (inv_xorshift(a2, 17) - b1) & m
    b0 = ref.rotl64(b1, 24) ^ c1
    c0 = (((c1 - d1) & m) * inv_odd64((1 + ((d1 << 1) & m)) & m)) & m
    d0 = ref.rotl64(d1, 32) ^ a1
    a0 = (((a1 - b0) & m) * inv_odd64((1 + ((b0 << 1) & m)) & m)) & m
    s[i0], s[i1], s[i2], s[i3] = a0, b0, c0, d0

def inv_hx_round(s: list[int], r: int) -> None:
    m = ref.U64_MASK
    s[:] = [s[(i + 11) & 15] for i in range(16)]
    s[0] ^= (s[5] & s[10])
    s[4] ^= (s[9] & s[14])
    s[8] ^= (s[13] & s[2])
    s[12] ^= (s[1] & s[6])
    inv_hx_qmix(s, 12, 1, 6, 11)
    inv_hx_qmix(s, 8, 13, 2, 7)
    inv_hx_qmix(s, 4, 9, 14, 3)
    inv_hx_qmix(s, 0, 5, 10, 15)
    inv_hx_qmix(s, 12, 13, 14, 15)
    inv_hx_qmix(s, 8, 9, 10, 11)
    inv_hx_qmix(s, 4, 5, 6, 7)
    inv_hx_qmix(s, 0, 1, 2, 3)
    rc0, rc1 = ref.HX_RC[2 * r], ref.HX_RC[2 * r + 1]
    s[15] = (s[15] - ref.rotl64(rc1, 37)) & m
    s[10] = (s[10] ^ ref.rotl64(rc0, 19)) & m
    s[5] = (s[5] - rc1) & m
    s[0] = (s[0] ^ rc0) & m

def main():
    assert os.path.exists(BIN), f"Binary not found: {BIN}"
    bin_label = os.path.relpath(BIN, ROOT) if os.path.abspath(BIN).startswith(os.path.abspath(ROOT) + os.sep) else os.path.basename(BIN)
    report = {"binary": bin_label, "binary_bytes": os.path.getsize(BIN), "tests": {}}
    tmp = tempfile.mkdtemp(prefix="aegis_verify_")
    try:
        # 1. Boot self-test + fault-probe
        r = run_bin("self-test")
        assert r.returncode == 0, f"self-test failed: {r.returncode} {r.stderr}"
        assert b"AEGIS_SELF_TEST PASS" in r.stdout
        fp = run_bin("fault-probe")
        assert fp.returncode == 108, f"fault-probe expected trap 8 (108), got {fp.returncode}"
        assert b"AEGIS_FAULT_HALT: HORNER_ESTRIN_MISMATCH" in fp.stderr
        report["tests"]["self_test_and_fault_probe"] = "PASS (self-test rc=0, fault-probe trap8 rc=108)"
        print("[1/7] PASS: boot self-test (rc=0) & live Horner!=Estrin fault-probe (trap 8 rc=108)")

        # Capture unthrottled native benchmark BEFORE the 5,432-spawn tamper torture heats the SoC
        b_res = run_bin("bench")
        assert b_res.returncode == 0
        bench_line = b_res.stdout.decode().strip()

        # 2. Cross-oracle bit-exact parity for OM-HELIX-1024 512-bit hash
        rng = random.Random(0xAE615001)
        hash_lens = [0, 1, 2, 3, 14, 15, 16, 31, 32, 33, 63, 64, 65, 1024, 65536]
        for n in hash_lens:
            data = bytes(rng.getrandbits(8) for _ in range(n))
            fpath = os.path.join(tmp, f"h_{n}.bin")
            open(fpath, "wb").write(data)
            r = run_bin("hash", fpath)
            assert r.returncode == 0, f"hash len={n} failed: {r.returncode}"
            got_hex = r.stdout.decode().strip()
            exp_hex = ref.hx_hash512(data).hex()
            assert got_hex == exp_hex, f"Hash mismatch at len={n}: {got_hex} != {exp_hex}"
        report["tests"]["helix1024_hash_parity"] = f"PASS ({len(hash_lens)}/{len(hash_lens)} lengths bit-exact 512-bit)"
        print(f"[2/7] PASS: OM-HELIX-1024 512-bit hash parity across {len(hash_lens)} boundary lengths (0..65536 B)")

        # 3. Cross-oracle bit-exact parity across ALL 3 MODES & boundary lengths
        key_f = os.path.join(tmp, "master.key")
        pad_f = os.path.join(tmp, "otp.pad")
        assert run_bin("keygen", key_f).returncode == 0
        assert run_bin("padgen", pad_f, "131072").returncode == 0
        key_bytes = open(key_f, "rb").read()
        pad_bytes = open(pad_f, "rb").read()
        assert len(key_bytes) == 64 and len(pad_bytes) == 131072

        mode_map = {"it": 1, "cascade": 2, "pq": 3}
        msg_lens = [0, 1, 14, 15, 16, 31, 32, 33, 257, 4096, 65536]
        total_parity = 0
        for mname, mcode in mode_map.items():
            for n in msg_lens:
                s_st = os.path.join(tmp, f"s_{mname}_{n}.state")
                r_st = os.path.join(tmp, f"r_{mname}_{n}.state")
                in_f = os.path.join(tmp, f"pt_{mname}_{n}.bin")
                ct_f = os.path.join(tmp, f"ct_{mname}_{n}.bin")
                out_f = os.path.join(tmp, f"dec_{mname}_{n}.bin")
                pt = bytes(rng.getrandbits(8) for _ in range(n))
                open(in_f, "wb").write(pt)
                init_args = ["init", s_st, key_f, pad_f] + (["pq"] if mname == "pq" else [])
                init_r_args = ["init", r_st, key_f, pad_f] + (["pq"] if mname == "pq" else [])
                assert run_bin(*init_args).returncode == 0
                assert run_bin(*init_r_args).returncode == 0
                sr = run_bin("seal", mname, s_st, key_f, pad_f, in_f, ct_f)
                assert sr.returncode == 0, f"seal {mname} len={n} failed: {sr.returncode} {sr.stderr}"
                env = open(ct_f, "rb").read()
                assert len(env) == 72 + n + 64
                nonce32 = env[40:72]
                exp_env = ref.aegis_seal_ref(mcode, 1, 0, key_bytes, pad_bytes, nonce32, b"", pt)
                assert env == exp_env, f"Envelope mismatch mode={mname} len={n}"
                opr = run_bin("open", r_st, key_f, pad_f, ct_f, out_f)
                assert opr.returncode == 0, f"open {mname} len={n} failed: {opr.returncode} {opr.stderr}"
                assert open(out_f, "rb").read() == pt
                total_parity += 1
        report["tests"]["aead_3mode_parity"] = f"PASS ({total_parity}/{total_parity} bit-exact across it/cascade/pq, 0..65536 B)"
        print(f"[3/7] PASS: All 3 modes (it/cascade/pq) bit-exact vs Python oracle ({total_parity} boundary cases)")

        # 4. EXHAUSTIVE EVERY-SINGLE-BIT FLIP TORTURE TEST
        t0 = time.monotonic()
        def exhaustive_bitflip_test(mode_name: str, msg_bytes: bytes):
            s_st = os.path.join(tmp, f"bf_s_{mode_name}.state")
            r_st_clean = os.path.join(tmp, f"bf_r_clean_{mode_name}.state")
            in_f = os.path.join(tmp, f"bf_pt_{mode_name}.bin")
            ct_f = os.path.join(tmp, f"bf_ct_{mode_name}.bin")
            open(in_f, "wb").write(msg_bytes)
            init_extra = ["pq"] if mode_name == "pq" else []
            assert run_bin("init", s_st, key_f, pad_f, *init_extra).returncode == 0
            assert run_bin("init", r_st_clean, key_f, pad_f, *init_extra).returncode == 0
            assert run_bin("seal", mode_name, s_st, key_f, pad_f, in_f, ct_f).returncode == 0
            orig_env = open(ct_f, "rb").read()
            orig_rst = open(r_st_clean, "rb").read()
            total_bits = len(orig_env) * 8
            caught = 0
            tamper_f = os.path.join(tmp, f"bf_tamper_{mode_name}.bin")
            test_rst = os.path.join(tmp, f"bf_rst_{mode_name}.state")
            leak_f = os.path.join(tmp, f"bf_leak_{mode_name}.bin")
            for byte_idx in range(len(orig_env)):
                for bit_idx in range(8):
                    mut = bytearray(orig_env)
                    mut[byte_idx] ^= (1 << bit_idx)
                    open(tamper_f, "wb").write(mut)
                    open(test_rst, "wb").write(orig_rst)
                    if os.path.exists(leak_f):
                        os.remove(leak_f)
                    res = run_bin("open", test_rst, key_f, pad_f, tamper_f, leak_f)
                    assert res.returncode in (77, 79, 80, 81), (
                        f"BIT FLIP ESCAPED! mode={mode_name} byte={byte_idx} bit={bit_idx} rc={res.returncode}"
                    )
                    assert not os.path.exists(leak_f), f"PLAINTEXT LEAKED on bit flip {byte_idx}:{bit_idx}"
                    # Verify sticky HALT latch was written to state file
                    st_after = open(test_rst, "rb").read()
                    assert st_after[5] == 1, f"HALT latch not tripped at {byte_idx}:{bit_idx}"
                    caught += 1
            return caught, total_bits

        c_cas, tot_cas = exhaustive_bitflip_test("cascade", b"SOVEREIGN-ONE-BIT-HALT-PROOF-CASCADE!")
        c_it, tot_it = exhaustive_bitflip_test("it", b"SOVEREIGN-ONE-BIT-HALT-PROOF-IT-ONLY!")
        c_pq, tot_pq = exhaustive_bitflip_test("pq", b"SOVEREIGN-ONE-BIT-HALT-PROOF-PQ-MODE!")

        # Also exhaustive 1-bit flip across ALL 1,280 bits of vault.state!
        st_orig_f = os.path.join(tmp, "bf_state_orig.state")
        assert run_bin("init", st_orig_f, key_f, pad_f).returncode == 0
        orig_st = open(st_orig_f, "rb").read()
        assert len(orig_st) == 160
        st_mut_f = os.path.join(tmp, "bf_state_mut.state")
        dummy_in = os.path.join(tmp, "dummy_in.bin")
        dummy_out = os.path.join(tmp, "dummy_out.bin")
        open(dummy_in, "wb").write(b"hello")
        c_st = 0
        for bi in range(len(orig_st)):
            for b in range(8):
                mut = bytearray(orig_st)
                mut[bi] ^= (1 << b)
                open(st_mut_f, "wb").write(mut)
                res = run_bin("seal", "cascade", st_mut_f, key_f, pad_f, dummy_in, dummy_out)
                assert res.returncode in (77, 78), f"State bit flip escaped at {bi}:{b} rc={res.returncode}"
                c_st += 1
        dt_bf = time.monotonic() - t0
        report["tests"]["exhaustive_1bit_tamper"] = {
            "cascade_bits_caught": f"{c_cas}/{tot_cas}",
            "it_only_bits_caught": f"{c_it}/{tot_it}",
            "pq_sponge_bits_caught": f"{c_pq}/{tot_pq}",
            "vault_state_bits_caught": f"{c_st}/{len(orig_st)*8}",
            "total_bits_caught": f"{c_cas + c_it + c_pq + c_st}/{tot_cas + tot_it + tot_pq + len(orig_st)*8}",
            "plaintext_bytes_leaked": 0,
            "elapsed_s": round(dt_bf, 2),
        }
        print(f"[4/7] PASS: Exhaustive 1-bit flip torture: CASCADE {c_cas}/{tot_cas}, IT-ONLY {c_it}/{tot_it}, PQ {c_pq}/{tot_pq}, STATE {c_st}/1280 (0 bytes leaked, {dt_bf:.2f}s)")

        # 5. Sticky HALT latch, Replay, Pad Reuse, Pad Exhaustion, Non-Canonical Tag, Oversized File
        s_st = os.path.join(tmp, "sm_s.state")
        r_st = os.path.join(tmp, "sm_r.state")
        m1_in = os.path.join(tmp, "m1.bin")
        m2_in = os.path.join(tmp, "m2.bin")
        c1_f = os.path.join(tmp, "c1.aegs")
        c2_f = os.path.join(tmp, "c2.aegs")
        d1_f = os.path.join(tmp, "d1.bin")
        d2_f = os.path.join(tmp, "d2.bin")
        open(m1_in, "wb").write(b"message one")
        open(m2_in, "wb").write(b"message two")
        assert run_bin("init", s_st, key_f, pad_f).returncode == 0
        assert run_bin("init", r_st, key_f, pad_f).returncode == 0
        assert run_bin("seal", "cascade", s_st, key_f, pad_f, m1_in, c1_f).returncode == 0
        assert run_bin("seal", "cascade", s_st, key_f, pad_f, m2_in, c2_f).returncode == 0
        # Open msg 1 validly
        assert run_bin("open", r_st, key_f, pad_f, c1_f, d1_f).returncode == 0
        assert open(d1_f, "rb").read() == b"message one"
        # Replay msg 1 -> MUST HALT with 79 and latch HALT!
        rep = run_bin("open", r_st, key_f, pad_f, c1_f, d2_f)
        assert rep.returncode == 79, f"Replay expected 79, got {rep.returncode}"
        # Now try valid msg 2 on the HALTED receiver -> MUST REFUSE with 78 (STICKY HALT LATCH)!
        latched = run_bin("open", r_st, key_f, pad_f, c2_f, d2_f)
        assert latched.returncode == 78, f"Sticky latch expected 78, got {latched.returncode}"
        assert not os.path.exists(d2_f)

        # Receiver pad-reuse rejection (valid seq=2 crafted with reused pad_off=0)
        r_st2 = os.path.join(tmp, "sm_r2.state")
        assert run_bin("init", r_st2, key_f, pad_f).returncode == 0
        assert run_bin("open", r_st2, key_f, pad_f, c1_f, d1_f).returncode == 0
        reuse_env = ref.aegis_seal_ref(2, 2, 0, key_bytes, pad_bytes, b"\x42" * 32, b"", b"reused pad!")
        reuse_f = os.path.join(tmp, "reuse.aegs")
        open(reuse_f, "wb").write(reuse_env)
        rr = run_bin("open", r_st2, key_f, pad_f, reuse_f, d2_f)
        assert rr.returncode == 79, f"Pad reuse expected 79, got {rr.returncode}"

        # Pad exhaustion test (tiny 150-byte pad: msg1=50B burns 114B, msg2=50B needs 114B > 36B left!)
        small_pad = os.path.join(tmp, "small.pad")
        sp_st = os.path.join(tmp, "sp.state")
        assert run_bin("padgen", small_pad, "150").returncode == 0
        assert run_bin("init", sp_st, key_f, small_pad).returncode == 0
        open(m1_in, "wb").write(b"A" * 50)
        assert run_bin("seal", "it", sp_st, key_f, small_pad, m1_in, c1_f).returncode == 0
        exh = run_bin("seal", "it", sp_st, key_f, small_pad, m1_in, c2_f)
        assert exh.returncode == 80, f"Pad exhaustion expected 80, got {exh.returncode}"
        # After exhaustion latch, even PQ mode on same state MUST refuse with 78!
        assert run_bin("seal", "pq", sp_st, key_f, small_pad, m1_in, c2_f).returncode == 78

        # Non-canonical Tag_A boundary suite (top-bit set AND exact M127 = 2^127 - 1 on BOTH lanes) -> MUST exit 81 + HALT
        base_it_env = open(c1_f, "rb").read()
        tag_a_off = 72 + 50
        m127_le = b"\xff" * 15 + b"\x7f"
        noncanon_cases = [
            ("lane1_topbit", lambda b: b.__setitem__(tag_a_off + 15, b[tag_a_off + 15] | 0x80)),
            ("lane2_topbit", lambda b: b.__setitem__(tag_a_off + 31, b[tag_a_off + 31] | 0x80)),
            ("lane1_eq_m127", lambda b: b.__setitem__(slice(tag_a_off, tag_a_off + 16), m127_le)),
            ("lane2_eq_m127", lambda b: b.__setitem__(slice(tag_a_off + 16, tag_a_off + 32), m127_le)),
        ]
        r_st3 = os.path.join(tmp, "sm_r3.state")
        nc_f = os.path.join(tmp, "nc.aegs")
        for cname, mutator in noncanon_cases:
            nc_env = bytearray(base_it_env)
            mutator(nc_env)
            open(nc_f, "wb").write(nc_env)
            assert run_bin("init", r_st3, key_f, small_pad).returncode == 0
            if os.path.exists(d2_f):
                os.remove(d2_f)
            ncr = run_bin("open", r_st3, key_f, small_pad, nc_f, d2_f)
            assert ncr.returncode == 81, f"Non-canonical {cname} expected 81, got {ncr.returncode}"
            assert not os.path.exists(d2_f), f"Plaintext leaked on non-canonical {cname}"
            assert open(r_st3, "rb").read()[5] == 1, f"HALT latch not set on non-canonical {cname}"

        # P=NP Mode-Downgrade Attack Test: forged valid PQ-SPONGE frame (with real master.key!)
        # sent to default (IT_REQUIRED), cascade-pinned, and it-pinned receivers MUST HALT (77) with 0 leak!
        forged_pq = ref.aegis_seal_ref(3, 1, 0, key_bytes, pad_bytes, b"\x99" * 32, b"", b"p-eq-np-downgrade!")
        forged_pq_f = os.path.join(tmp, "forged_pq.aegs")
        open(forged_pq_f, "wb").write(forged_pq)
        for pol_args in [[], ["cascade"], ["it"]]:
            r_pol = os.path.join(tmp, f"sm_r_pol_{'_'.join(pol_args) or 'default'}.state")
            assert run_bin("init", r_pol, key_f, pad_f, *pol_args).returncode == 0
            if os.path.exists(d2_f):
                os.remove(d2_f)
            dr = run_bin("open", r_pol, key_f, pad_f, forged_pq_f, d2_f)
            assert dr.returncode == 77, f"Mode downgrade escaped policy={pol_args}: rc={dr.returncode}"
            assert b"MODE_POLICY_DOWNGRADE_REJECTED" in dr.stderr
            assert not os.path.exists(d2_f), f"Plaintext leaked on mode downgrade policy={pol_args}"
            assert open(r_pol, "rb").read()[5] == 1, f"HALT latch not tripped on mode downgrade policy={pol_args}"

        # Distinct Tag_B failure message on CASCADE (flip 1 bit in Tag_B) -> exit 77 + HELIX1024_MAC_FAILED
        r_tagb = os.path.join(tmp, "sm_r_tagb.state")
        assert run_bin("init", r_tagb, key_f, pad_f).returncode == 0
        cas_env = ref.aegis_seal_ref(2, 1, 0, key_bytes, pad_bytes, b"\x55" * 32, b"", b"check tag B")
        cas_mut = bytearray(cas_env)
        cas_mut[-1] ^= 1
        cas_mut_f = os.path.join(tmp, "cas_tagb.aegs")
        open(cas_mut_f, "wb").write(cas_mut)
        tbr = run_bin("open", r_tagb, key_f, pad_f, cas_mut_f, d2_f)
        assert tbr.returncode == 77 and b"HELIX1024_MAC_FAILED" in tbr.stderr and not os.path.exists(d2_f)

        # Oversized input (> 65536 B) -> fail closed with EXIT_IO (3)
        big_f = os.path.join(tmp, "big.bin")
        open(big_f, "wb").write(b"Z" * 65537)
        s_st2 = os.path.join(tmp, "sm_s2.state")
        assert run_bin("init", s_st2, key_f, pad_f, "pq").returncode == 0
        assert run_bin("seal", "pq", s_st2, key_f, pad_f, big_f, c2_f).returncode == 3

        # cmd_seal RO-state fail-closed test: state MUST commit BEFORE emitting ciphertext (zero two-time pad!)
        ro_st = os.path.join(tmp, "sm_ro.state")
        ro_ct = os.path.join(tmp, "sm_ro.aegs")
        assert run_bin("init", ro_st, key_f, pad_f, "it").returncode == 0
        os.chmod(ro_st, 0o444)
        try:
            ro_r = run_bin("seal", "it", ro_st, key_f, pad_f, m1_in, ro_ct)
            assert ro_r.returncode == 3, f"RO state seal expected 3, got {ro_r.returncode}"
            assert not os.path.exists(ro_ct), "Ciphertext emitted despite failed vault.state commit (two-time-pad risk!)"
        finally:
            os.chmod(ro_st, 0o600)

        # cmd_seal seq == u64::MAX wraparound rejection -> MUST exit 79, latch HALT, write 0 bytes
        maxseq_st = os.path.join(tmp, "sm_maxseq.state")
        maxseq_ct = os.path.join(tmp, "sm_maxseq.aegs")
        assert run_bin("init", maxseq_st, key_f, pad_f).returncode == 0
        ms_raw = bytearray(open(maxseq_st, "rb").read())
        struct.pack_into("<Q", ms_raw, 8, (1 << 64) - 1)
        ms_raw[96:160] = ref.hx_state_mac512(key_bytes, bytes(ms_raw[:96]))
        open(maxseq_st, "wb").write(ms_raw)
        msr = run_bin("seal", "cascade", maxseq_st, key_f, pad_f, m1_in, maxseq_ct)
        assert msr.returncode == 79 and not os.path.exists(maxseq_ct) and open(maxseq_st, "rb").read()[5] == 1

        # cmd_seal policy downgrade MUST also latch sticky HALT (exit 77 -> follow-up exit 78)
        spol_st = os.path.join(tmp, "sm_spol.state")
        spol_ct = os.path.join(tmp, "sm_spol.aegs")
        assert run_bin("init", spol_st, key_f, pad_f).returncode == 0
        spr = run_bin("seal", "pq", spol_st, key_f, pad_f, m1_in, spol_ct)
        assert spr.returncode == 77 and not os.path.exists(spol_ct) and open(spol_st, "rb").read()[5] == 1
        assert run_bin("seal", "cascade", spol_st, key_f, pad_f, m1_in, spol_ct).returncode == 78

        # state_verify_mem structural bound check (corrupt padCursor > padTotal with valid MAC -> reject 77)
        badcur_st = os.path.join(tmp, "sm_badcur.state")
        assert run_bin("init", badcur_st, key_f, pad_f).returncode == 0
        bc_raw = bytearray(open(badcur_st, "rb").read())
        struct.pack_into("<Q", bc_raw, 16, 131073)
        bc_raw[96:160] = ref.hx_state_mac512(key_bytes, bytes(bc_raw[:96]))
        open(badcur_st, "wb").write(bc_raw)
        assert run_bin("seal", "cascade", badcur_st, key_f, pad_f, m1_in, c2_f).returncode == 77

        # parseDecU64 boundary suite (2^63 - 1, 2^63, 2^64 - 1, 2^64 + 3, 10^20 - 1) -> clean exit 2 (NO trap 5, NO wrap!)
        for bad_num in ["9223372036854775807", "9223372036854775808", "18446744073709551615", "18446744073709551619", "99999999999999999999"]:
            npf = os.path.join(tmp, f"badnum_{bad_num}.pad")
            bnr = run_bin("padgen", npf, bad_num)
            assert bnr.returncode == 2 and not os.path.exists(npf), f"parseDecU64 failed on {bad_num}: rc={bnr.returncode}"

        # Non-zero Associated Data (AD) parity (1..4096 B, incl. max 69,768 B frame) + AD flip + AD/CT boundary shift!
        for ad_len, ct_len in [(1, 1), (15, 15), (16, 16), (4096, 65536)]:
            ad_b = bytes((i * 7 + 1) & 0xff for i in range(ad_len))
            pt_b = bytes((i * 13 + 3) & 0xff for i in range(ct_len))
            env_ad = ref.aegis_seal_ref(2, 1, 0, key_bytes, pad_bytes, b"\xaa" * 32, ad_b, pt_b)
            ef_ad = os.path.join(tmp, f"ad_{ad_len}_{ct_len}.aegs")
            of_ad = os.path.join(tmp, f"ad_{ad_len}_{ct_len}.out")
            rs_ad = os.path.join(tmp, f"ad_{ad_len}_{ct_len}.state")
            open(ef_ad, "wb").write(env_ad)
            assert run_bin("init", rs_ad, key_f, pad_f).returncode == 0
            assert run_bin("open", rs_ad, key_f, pad_f, ef_ad, of_ad).returncode == 0
            assert open(of_ad, "rb").read() == pt_b
            # 1-bit flip in AD -> MUST HALT with 0 plaintext leaked
            mut_ad = bytearray(env_ad)
            mut_ad[72] ^= 1
            open(ef_ad, "wb").write(mut_ad)
            assert run_bin("init", rs_ad, key_f, pad_f).returncode == 0
            os.remove(of_ad)
            assert run_bin("open", rs_ad, key_f, pad_f, ef_ad, of_ad).returncode == 77
            assert not os.path.exists(of_ad) and open(rs_ad, "rb").read()[5] == 1
            # AD/CT boundary shift (same total bytes!) -> MUST HALT with 0 plaintext leaked
            mut_sh = bytearray(env_ad)
            struct.pack_into("<QQ", mut_sh, 24, ad_len - 1, ct_len + 1)
            open(ef_ad, "wb").write(mut_sh)
            assert run_bin("init", rs_ad, key_f, pad_f).returncode == 0
            assert run_bin("open", rs_ad, key_f, pad_f, ef_ad, of_ad).returncode in (77, 81)
            assert not os.path.exists(of_ad) and open(rs_ad, "rb").read()[5] == 1

        report["tests"]["state_machine_failsafes"] = (
            "PASS (replay=79, sticky_halt=78, pad_reuse=79, pad_exhaust=80, noncanon_4x=81, "
            "downgrade_open_3x=77, downgrade_seal_latch=77->78, ro_state_no_2tp=3, seq_u64max=79, "
            "bad_padcur=77, parseDecU64_5x=2, ad_4x_flip_shift=PASS, tagB=77, oversize_failclosed=3)"
        )
        print("[5/7] PASS: Fail-stop state machine (replay, sticky latch, pad reuse/exhaust, 4x non-canon M127, 4x P=NP downgrade, RO-state no-2TP, seq u64::MAX, parseDecU64 5x, AD 1..4096B parity+flip+shift)")

        # 6. Binary anti-virus self-seal + Shamir (3, 5) threshold secret sharing
        bin_copy = os.path.join(tmp, "omega-aegis-copy")
        man_f = os.path.join(tmp, "omega-aegis.agmf")
        shutil.copyfile(BIN, bin_copy)
        assert run_bin("seal-file", key_f, bin_copy, man_f).returncode == 0
        assert run_bin("verify-file", key_f, bin_copy, man_f).returncode == 0
        bin_orig = open(bin_copy, "rb").read()
        patch_offs = sorted(set(
            off for off in [0, 4, 16, 4096, 16384, 32768, 65536, len(bin_orig) // 3, len(bin_orig) // 2, len(bin_orig) - 1]
            if off < len(bin_orig)
        ))
        for off in patch_offs:
            mut = bytearray(bin_orig)
            mut[off] ^= 1
            open(bin_copy, "wb").write(mut)
            vr = run_bin("verify-file", key_f, bin_copy, man_f)
            assert vr.returncode == 77, f"Binary 1-bit patch at {off} escaped! rc={vr.returncode}"
        open(bin_copy, "wb").write(bin_orig)
        # Flip 1 bit in manifest itself
        man_orig = open(man_f, "rb").read()
        for off in [0, 8, 20, 90, 143]:
            mut = bytearray(man_orig)
            mut[off] ^= 0x80
            open(man_f, "wb").write(mut)
            assert run_bin("verify-file", key_f, bin_copy, man_f).returncode == 77

        # Shamir (3, 5) split & all C(5, 3) = 10 subset reconstructions
        sh_pfx = os.path.join(tmp, "share")
        assert run_bin("split", "3", "5", key_f, sh_pfx).returncode == 0
        shares = [f"{sh_pfx}.{i}" for i in range(1, 6)]
        rec_f = os.path.join(tmp, "reconstructed.key")
        subsets_ok = 0
        for combo in itertools.combinations(shares, 3):
            if os.path.exists(rec_f):
                os.remove(rec_f)
            cr = run_bin("combine", "3", rec_f, *combo)
            assert cr.returncode == 0, f"Shamir combine failed for {combo}: {cr.returncode}"
            assert open(rec_f, "rb").read() == key_bytes
            subsets_ok += 1
        # Duplicate share rejected (82), 2 shares rejected (2), 1-bit tampered share rejected (82)
        assert run_bin("combine", "3", rec_f, shares[0], shares[0], shares[1]).returncode == 82
        assert run_bin("combine", "3", rec_f, shares[0], shares[1]).returncode == 2
        sh_orig = open(shares[0], "rb").read()
        tampered_sh = os.path.join(tmp, "share.tamper")
        for off in [0, 7, 16, 55, 95, 96, 127]:
            mut = bytearray(sh_orig)
            mut[off] ^= 1
            open(tampered_sh, "wb").write(mut)
            assert run_bin("combine", "3", rec_f, tampered_sh, shares[1], shares[2]).returncode == 82
        # Non-canonical Shamir share values (== M127 and bit-127 set) WITH recomputed valid unkeyed seal -> MUST still reject (82)!
        for nc_val in [b"\xff" * 15 + b"\x7f", b"\x00" * 15 + b"\x80"]:
            mut = bytearray(sh_orig)
            mut[16:32] = nc_val
            mut[96:128] = ref.hx_sponge(0x5348414d495206, bytes(mut[:96]), 0x4c, 32)
            open(tampered_sh, "wb").write(mut)
            assert run_bin("combine", "3", rec_f, tampered_sh, shares[1], shares[2]).returncode == 82
        # Mismatched total-shares header byte `n` across shares WITH recomputed valid unkeyed seal -> MUST reject (82)!
        mut_n = bytearray(sh_orig)
        mut_n[6] = 6
        mut_n[96:128] = ref.hx_sponge(0x5348414d495206, bytes(mut_n[:96]), 0x4c, 32)
        open(tampered_sh, "wb").write(mut_n)
        if os.path.exists(rec_f):
            os.remove(rec_f)
        assert run_bin("combine", "3", rec_f, shares[1], tampered_sh, shares[2]).returncode == 82
        assert not os.path.exists(rec_f)
        # Max Shamir (16, 16) split & combine parity
        sh16_pfx = os.path.join(tmp, "share16")
        assert run_bin("split", "16", "16", key_f, sh16_pfx).returncode == 0
        sh16_list = [f"{sh16_pfx}.{i}" for i in range(1, 17)]
        assert run_bin("combine", "16", rec_f, *sh16_list).returncode == 0
        assert open(rec_f, "rb").read() == key_bytes
        # Exact 262,144 B file boundary (hash + seal-file + verify-file) & 262,145 B oversize fail-closed (rc=3)
        f256 = os.path.join(tmp, "exact256k.bin")
        f256p1 = os.path.join(tmp, "over256k.bin")
        man256 = os.path.join(tmp, "exact256k.agmf")
        d256 = bytes((i * 31) & 0xff for i in range(262144))
        open(f256, "wb").write(d256)
        open(f256p1, "wb").write(d256 + b"X")
        rh256 = run_bin("hash", f256)
        assert rh256.returncode == 0 and rh256.stdout.decode().strip() == ref.hx_hash512(d256).hex()
        assert run_bin("hash", f256p1).returncode == 3
        assert run_bin("seal-file", key_f, f256, man256).returncode == 0
        assert run_bin("verify-file", key_f, f256, man256).returncode == 0
        assert run_bin("seal-file", key_f, f256p1, man256).returncode == 3

        report["tests"]["self_binary_and_shamir"] = (
            f"PASS (self-binary 10/10 patches + manifest 5/5 + 256KiB boundary/oversize, "
            f"Shamir C(5,3)={subsets_ok}/10 + (16,16) exact, 7/7 flips + 2/2 non-canon M127 + mismatched-n caught)"
        )
        print(f"[6/7] PASS: Self-binary manifest ({len(bin_orig)} B, 10/10 patches, 256KiB exact/+1B) & Shamir (3,5)/(16,16) (10/10 subsets + 10/10 share tampers/noncanon/mismatch-n caught)")

        # 7. Cryptanalytic Verification of OM-HELIX-1024: Round Invertibility + Strict Avalanche Criterion (SAC)
        inv_ok = 0
        for _ in range(500):
            s0 = [rng.getrandbits(64) for _ in range(16)]
            s1 = list(s0)
            r_idx = rng.randrange(24)
            ref.hx_round(s1, r_idx)
            inv_hx_round(s1, r_idx)
            assert s1 == s0
            inv_ok += 1

        sac_results = {}
        trials = 256
        for n_rounds in [1, 2, 3, 4, 6, 12, 24]:
            total_hd = 0
            bit_counts = [0] * 1024
            for t in range(trials):
                s_a = [rng.getrandbits(64) for _ in range(16)]
                s_b = list(s_a)
                lane = t & 15
                bit = (t >> 4) & 63
                s_b[lane] ^= (1 << bit)
                ref.hx_permute(s_a, rounds=n_rounds)
                ref.hx_permute(s_b, rounds=n_rounds)
                hd = 0
                for li in range(16):
                    diff = s_a[li] ^ s_b[li]
                    hd += diff.bit_count()
                    if n_rounds == 24:
                        for bi in range(64):
                            if (diff >> bi) & 1:
                                bit_counts[li * 64 + bi] += 1
                total_hd += hd
            avg_pct = 100.0 * total_hd / (trials * 1024)
            entry = {"avg_flip_pct": round(avg_pct, 3)}
            if n_rounds == 24:
                min_p = 100.0 * min(bit_counts) / trials
                max_p = 100.0 * max(bit_counts) / trials
                entry["min_bit_pct"] = round(min_p, 2)
                entry["max_bit_pct"] = round(max_p, 2)
                assert 49.0 <= avg_pct <= 51.0, f"SAC bias at 24 rounds: {avg_pct}%"
            sac_results[f"rounds_{n_rounds}"] = entry

        report["tests"]["helix1024_cryptanalysis"] = {
            "round_invertibility_trials": f"{inv_ok}/500 exact",
            "sac_avalanche": sac_results,
        }
        report["bench_raw"] = bench_line
        print(f"[7/7] PASS: OM-HELIX-1024 invertibility ({inv_ok}/500) & SAC avalanche: R1={sac_results['rounds_1']['avg_flip_pct']}%, R2={sac_results['rounds_2']['avg_flip_pct']}%, R3={sac_results['rounds_3']['avg_flip_pct']}%, R24={sac_results['rounds_24']['avg_flip_pct']}%")
        print(f"BENCH: {bench_line}")

        out_json = os.environ.get("AEGIS_OUT_JSON", os.path.join(ROOT, "docs", "evidence", "verification_results.json"))
        open(out_json, "w").write(json.dumps(report, indent=2) + "\n")
        print(f"ALL 7 VERIFICATION SUITES PASSED. Receipt written to {out_json}")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

if __name__ == "__main__":
    main()

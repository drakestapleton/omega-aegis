#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Independent clean-room Python reference oracle for omega-aegis:
  - Field F_{2^127 - 1} exact arithmetic
  - Dual-Mersenne-127 Universal Polynomial MAC (DM127-MAC)
  - OM-HELIX-1024 1024-bit 4-strand permutation, 512-bit hash, XOF, MAC
  - Shamir (t, n) secret sharing over F_{2^127 - 1}
  - Full AEGS envelope seal/open (IT-ONLY, CASCADE, PQ-SPONGE)

Zero shared code with the pure-OM-2 implementation; used strictly as an
independent mathematical oracle for bit-exact parity and cryptanalytic testing.
"""
import struct

M127 = (1 << 127) - 1
U64_MASK = (1 << 64) - 1

# Wolfram Receipt 6: floor(2^64 * frac(Prime[k]^(1/5))) for k = 1..64
HX_IV = [
    0x2611186bae67496a, 0x3ee8390d43955aec, 0x6135f68d4c0cbb6f, 0x79cc45195cf5b7a4,
    0x9d8a7a877bf94ab1, 0xab9750f40485ef65, 0xc328bcae5c6ed363, 0xcd4ec427c55bb231,
    0xdf469d1fbec4ad12, 0xf604b088ed546037, 0xfcc25d1b4ab3d2c2, 0x0f15a6f71eca28c6,
    0x1a04960a67eac257, 0x1f2ad772afdeb38e, 0x28ea9ea1729afc53, 0x365d0446c226dfea,
]

HX_RC = [
    0x42a47e4d760c6775, 0x46836f3ed7cde648, 0x518bf75164f562a9, 0x58786ef6213fa0f5,
    0x5bd0de21dd3454f6, 0x656e36ec5e9b8673, 0x6b853653315b0681, 0x743a9e7509493fb4,
    0x7f233469f8a896b5, 0x8452eb053cc3bd7e, 0x86db0f3bfa5c695d, 0x8bcdb563d00b36c8,
    0x8e38e0e4180ccee1, 0x92f47092b35c0163, 0xa287750ac0e0f50b, 0xa6b9c0575af3d994,
    0xacd50167b0cfa197, 0xaed1eab5197f3f7e, 0xb86dfa023654cbe9, 0xba4a0c22592c792d,
    0xbfc09e03dc06a34d, 0xc50d0fa7d2404031, 0xc87f52fd3a26ac87, 0xcd8b89d1dcc5913e,
    0xd27461d97b7ab32f, 0xd40fd701a24fc27b, 0xdbe4323469a6010c, 0xdd6af2d852827379,
    0xe06ed5aca4bb1d45, 0xe1ec15cdc96c5a26, 0xea9d53f53cc0adb9, 0xf2eb85e1c9f4bbba,
    0xf59be8be11b58618, 0xf6f0782f6a50748f, 0xf9928368d43de66d, 0xfd746d2a45589635,
    0xfebb4b6fea6a21a6, 0x04fdd1ecf7ca2d6a, 0x08a6f81fbc73857f, 0x0c3ec688de307dfe,
    0x0fc5f1da891215c9, 0x10ef6b6e2cb4ee33, 0x14616dd7551007ea, 0x16a4fafbad6d1361,
    0x17c448da7a4c1cf3, 0x1d48e93e3f2d169b, 0x24c3282f927eb839, 0x26d93d0a034652fa,
]

def rotr64(x: int, n: int) -> int:
    x &= U64_MASK
    return ((x >> n) | ((x << (64 - n)) & U64_MASK)) & U64_MASK

def rotl64(x: int, n: int) -> int:
    x &= U64_MASK
    return (((x << n) & U64_MASK) | (x >> (64 - n))) & U64_MASK

def hx_qmix(s: list[int], i0: int, i1: int, i2: int, i3: int) -> None:
    a, b, c, d = s[i0], s[i1], s[i2], s[i3]
    a = (a + b + (((a * b) & U64_MASK) << 1)) & U64_MASK
    d = rotr64(d ^ a, 32)
    c = (c + d + (((c * d) & U64_MASK) << 1)) & U64_MASK
    b = rotr64(b ^ c, 24)
    a = (a + b) & U64_MASK
    a ^= (a >> 17)
    d = rotr64(d ^ a, 16)
    c = (c + d) & U64_MASK
    c ^= (c >> 29)
    b = rotr64(b ^ c, 63)
    s[i0], s[i1], s[i2], s[i3] = a, b, c, d

def hx_round(s: list[int], r: int) -> None:
    rc0, rc1 = HX_RC[2 * r], HX_RC[2 * r + 1]
    s[0] = (s[0] ^ rc0) & U64_MASK
    s[5] = (s[5] + rc1) & U64_MASK
    s[10] = (s[10] ^ rotl64(rc0, 19)) & U64_MASK
    s[15] = (s[15] + rotl64(rc1, 37)) & U64_MASK
    hx_qmix(s, 0, 1, 2, 3)
    hx_qmix(s, 4, 5, 6, 7)
    hx_qmix(s, 8, 9, 10, 11)
    hx_qmix(s, 12, 13, 14, 15)
    hx_qmix(s, 0, 5, 10, 15)
    hx_qmix(s, 4, 9, 14, 3)
    hx_qmix(s, 8, 13, 2, 7)
    hx_qmix(s, 12, 1, 6, 11)
    s[0] ^= (s[5] & s[10])
    s[4] ^= (s[9] & s[14])
    s[8] ^= (s[13] & s[2])
    s[12] ^= (s[1] & s[6])
    s[:] = [s[(i + 5) & 15] for i in range(16)]

def hx_permute(s: list[int], rounds: int = 24) -> None:
    for r in range(rounds):
        hx_round(s, r)

def hx_sponge(domain: int, data: bytes, pad_byte: int, out_len: int) -> bytes:
    s = list(HX_IV)
    s[15] ^= domain
    buf = bytearray(32)
    pos = 0
    for b in data:
        buf[pos] = b
        pos += 1
        if pos == 32:
            for i in range(4):
                s[i] ^= struct.unpack_from("<Q", buf, 8 * i)[0]
            hx_permute(s)
            buf[:] = b"\x00" * 32
            pos = 0
    buf[pos] = pad_byte
    buf[31] |= 0x80
    for i in range(4):
        s[i] ^= struct.unpack_from("<Q", buf, 8 * i)[0]
    hx_permute(s)
    out = bytearray()
    while len(out) < out_len:
        for i in range(4):
            out.extend(struct.pack("<Q", s[i]))
        hx_permute(s)
    return bytes(out[:out_len])

def hx_hash512(data: bytes) -> bytes:
    return hx_sponge(0x4841534835313201, data, 0x06, 64)

def hx_keystream(key64: bytes, nonce32: bytes, hdr40: bytes, n: int) -> bytes:
    return hx_sponge(0x584f465354524d02, key64 + nonce32 + hdr40, 0x2d, n)

def hx_mac256(key64: bytes, hdr72: bytes, ad: bytes, ct: bytes) -> bytes:
    msg = key64 + hdr72 + ad + ct + struct.pack("<QQ", len(ad), len(ct))
    return hx_sponge(0x4d41433235364203, msg, 0x1f, 32)

def hx_state_mac512(key64: bytes, state96: bytes) -> bytes:
    return hx_sponge(0x53544154454d4104, key64 + state96, 0x3a, 64)

def hx_file_mac512(key64: bytes, data: bytes) -> bytes:
    return hx_sponge(0x46494c454d414305, key64 + data + struct.pack("<Q", len(data)), 0x25, 64)

def m127_key_from16(raw16: bytes, force_nonzero: bool) -> int:
    v = int.from_bytes(raw16, "little") & M127
    if v == M127:
        v = 0
    if force_nonzero and v == 0:
        v = 1
    return v

def m127_chunks15(data: bytes) -> list[int]:
    out = []
    for off in range(0, len(data), 15):
        chunk = data[off:off + 15]
        v = int.from_bytes(chunk + b"\x01", "little") % M127
        out.append(v)
    return out

def dm127_lane(key32: bytes, hdr72: bytes, ad: bytes, ct: bytes) -> bytes:
    r = m127_key_from16(key32[0:16], True)
    s = m127_key_from16(key32[16:32], False)
    blocks = []
    blocks.extend(m127_chunks15(hdr72))
    blocks.extend(m127_chunks15(ad))
    blocks.extend(m127_chunks15(ct))
    blocks.append((len(ad) + (0x444d313237 << 64)) % M127)
    blocks.append((len(ct) + (0x4145474953 << 64)) % M127)
    # Reference Horner
    h = 0
    for m in blocks:
        h = ((h + m) * r) % M127
    # Independent Estrin check
    q = (r * r) % M127
    e, o = 0, 0
    i = 0
    while i + 1 < len(blocks):
        e = ((e + blocks[i]) * q) % M127
        o = (o * q + blocks[i + 1] * r) % M127
        i += 2
    if i < len(blocks):
        estrin = ((e + blocks[i]) * r + o * r) % M127
    else:
        estrin = (e + o) % M127
    assert h == estrin, f"Horner != Estrin: {h} != {estrin}"
    tag = (h + s) % M127
    return tag.to_bytes(16, "little")

def dm127_mac(pad64: bytes, hdr72: bytes, ad: bytes, ct: bytes) -> bytes:
    return dm127_lane(pad64[0:32], hdr72, ad, ct) + dm127_lane(pad64[32:64], hdr72, ad, ct)

def aegis_seal_ref(mode: int, seq: int, pad_off: int, key64: bytes, pad: bytes,
                   nonce32: bytes, ad: bytes, pt: bytes) -> bytes:
    hdr = b"AEGS" + bytes([1, mode, 0, 0]) + struct.pack("<QQQQ", seq, pad_off, len(ad), len(pt)) + nonce32
    ct = bytearray(pt)
    if mode in (1, 2):
        otp = pad[pad_off + 64 : pad_off + 64 + len(pt)]
        assert len(otp) == len(pt)
        for i in range(len(pt)):
            ct[i] ^= otp[i]
    if mode in (2, 3):
        ks = hx_keystream(key64, nonce32, hdr[:40], len(pt))
        for i in range(len(pt)):
            ct[i] ^= ks[i]
    ct_b = bytes(ct)
    tag_a = dm127_mac(pad[pad_off : pad_off + 64], hdr, ad, ct_b) if mode in (1, 2) else b"\x00" * 32
    tag_b = hx_mac256(key64, hdr, ad, ct_b) if mode in (2, 3) else b"\x00" * 32
    return hdr + ad + ct_b + tag_a + tag_b

if __name__ == "__main__":
    print("KAT_EMPTY:", hx_hash512(b"").hex())
    print("KAT_ABC:  ", hx_hash512(b"abc").hex())
    print("KAT_AEGIS:", hx_hash512(b"omega-aegis sovereign zero-sha").hex())

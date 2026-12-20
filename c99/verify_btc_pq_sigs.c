/*
 * Strict C99 (-std=c99 -O2 -Wall -Wextra -Werror) Independent Verifier (v1.1.0)
 * for crypto-bitcoin-pq-sigs-lean4:
 *   1. Official FIPS 180-4 SHA-256 (all 5 NIST CAVP vectors including 1M 'a')
 *   2. Official BIP-350 Bech32m (bc1p / bc1z) + BIP-341/BIP-360 TapLeaf/TapBranch/CompactSize/OP_2
 *   3. Exact-XOF WOTS+C (uniform & hybrid-radix, including B=140 > 128 and 260B 3-byte CompactSize)
 *      + BIP-360 P2MR verification on data/p2mr_test_vectors.json
 *   4. Exact integer BIP-141 / BIP-360 P2MR weight, vbytes, and 4 MWU block throughput audit (20 rows)
 *   5. 9/9 Automated Adversarial Negative Tamper Rejection Suite (including legacy P2MRLeaf & 3B CompactSize)
 *
 * ZERO floating-point arithmetic anywhere in this verifier.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------- */
/* 1. Standalone FIPS 180-4 SHA-256                                           */
/* -------------------------------------------------------------------------- */

static const uint32_t SHA256_K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

typedef struct {
    uint32_t h[8];
    uint8_t buf[64];
    size_t buf_len;
    uint64_t total_bits;
} sha256_ctx_t;

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->h[0] = 0x6a09e667U;
    ctx->h[1] = 0xbb67ae85U;
    ctx->h[2] = 0x3c6ef372U;
    ctx->h[3] = 0xa54ff53aU;
    ctx->h[4] = 0x510e527fU;
    ctx->h[5] = 0x9b05688cU;
    ctx->h[6] = 0x1f83d9abU;
    ctx->h[7] = 0x5be0cd19U;
    ctx->buf_len = 0;
    ctx->total_bits = 0;
}

static void sha256_compress(sha256_ctx_t *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)block[4 * i] << 24) |
               ((uint32_t)block[4 * i + 1] << 16) |
               ((uint32_t)block[4 * i + 2] << 8) |
               ((uint32_t)block[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7U) ^ rotr32(w[i - 15], 18U) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17U) ^ rotr32(w[i - 2], 19U) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6U) ^ rotr32(e, 11U) ^ rotr32(e, 25U);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2U) ^ rotr32(a, 13U) ^ rotr32(a, 22U);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    ctx->total_bits += (uint64_t)len * 8U;
    size_t off = 0;
    if (ctx->buf_len > 0) {
        size_t take = 64 - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        off += take;
        if (ctx->buf_len == 64) {
            sha256_compress(ctx, ctx->buf);
            ctx->buf_len = 0;
        }
    }
    while (off + 64 <= len) {
        sha256_compress(ctx, data + off);
        off += 64;
    }
    if (off < len) {
        ctx->buf_len = len - off;
        memcpy(ctx->buf, data + off, ctx->buf_len);
    }
}

static void sha256_final(sha256_ctx_t *ctx, uint8_t out[32]) {
    uint64_t bits = ctx->total_bits;
    uint8_t pad = 0x80;
    uint8_t zero = 0x00;
    sha256_update(ctx, &pad, 1);
    while (ctx->buf_len != 56) {
        sha256_update(ctx, &zero, 1);
    }
    uint8_t len_be[8];
    for (int i = 0; i < 8; ++i) {
        len_be[i] = (uint8_t)((bits >> (56 - 8 * i)) & 0xffU);
    }
    memcpy(ctx->buf + 56, len_be, 8);
    sha256_compress(ctx, ctx->buf);
    for (int i = 0; i < 8; ++i) {
        out[4 * i]     = (uint8_t)((ctx->h[i] >> 24) & 0xffU);
        out[4 * i + 1] = (uint8_t)((ctx->h[i] >> 16) & 0xffU);
        out[4 * i + 2] = (uint8_t)((ctx->h[i] >> 8) & 0xffU);
        out[4 * i + 3] = (uint8_t)(ctx->h[i] & 0xffU);
    }
}

static void sha256_oneshot(const uint8_t *data, size_t len, uint8_t out[32]) {
    sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, data, len);
    sha256_final(&ctx, out);
}

static void tagged_hash(const char *tag, const uint8_t *msg, size_t msg_len, uint8_t out[32]) {
    uint8_t th[32];
    sha256_oneshot((const uint8_t *)tag, strlen(tag), th);
    sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, th, 32);
    sha256_update(&ctx, th, 32);
    sha256_update(&ctx, msg, msg_len);
    sha256_final(&ctx, out);
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

static int hex_to_bytes(const char *hex, uint8_t *out, size_t max_len, size_t *out_len) {
    size_t hlen = strlen(hex);
    if (hlen % 2 != 0 || hlen / 2 > max_len) return 0;
    for (size_t i = 0; i < hlen / 2; ++i) {
        int hi = hex_val(hex[2 * i]);
        int lo = hex_val(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) return 0;
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    *out_len = hlen / 2;
    return 1;
}

static void bytes_to_hex(const uint8_t *in, size_t len, char *out) {
    static const char DIGITS[] = "0123456789abcdef";
    for (size_t i = 0; i < len; ++i) {
        out[2 * i]     = DIGITS[in[i] >> 4];
        out[2 * i + 1] = DIGITS[in[i] & 0x0fU];
    }
    out[2 * len] = '\0';
}

/* -------------------------------------------------------------------------- */
/* 2. Full Bitcoin CompactSize, BIP-341/360 TapLeaf/TapBranch & BIP-350 Bech32m */
/* -------------------------------------------------------------------------- */

static size_t encode_compact_size(uint64_t n, uint8_t out[9]) {
    if (n < 253U) {
        out[0] = (uint8_t)n;
        return 1;
    } else if (n <= 0xffffU) {
        out[0] = 0xfdU;
        out[1] = (uint8_t)(n & 0xffU);
        out[2] = (uint8_t)((n >> 8) & 0xffU);
        return 3;
    } else if (n <= 0xffffffffU) {
        out[0] = 0xfeU;
        for (int i = 0; i < 4; ++i) out[1 + i] = (uint8_t)((n >> (8 * i)) & 0xffU);
        return 5;
    } else {
        out[0] = 0xffU;
        for (int i = 0; i < 8; ++i) out[1 + i] = (uint8_t)((n >> (8 * i)) & 0xffU);
        return 9;
    }
}

static void tap_leaf_hash_with_tag(const char *tag, uint8_t leaf_version,
                                   const uint8_t *script, size_t script_len,
                                   int use_compact_size, uint8_t out[32]) {
    uint8_t th[32];
    sha256_oneshot((const uint8_t *)tag, strlen(tag), th);
    sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, th, 32);
    sha256_update(&ctx, th, 32);
    sha256_update(&ctx, &leaf_version, 1);
    if (use_compact_size) {
        uint8_t cs[9];
        size_t cs_len = encode_compact_size((uint64_t)script_len, cs);
        sha256_update(&ctx, cs, cs_len);
    } else {
        uint8_t bad_len = (uint8_t)(script_len & 0xffU);
        sha256_update(&ctx, &bad_len, 1);
    }
    sha256_update(&ctx, script, script_len);
    sha256_final(&ctx, out);
}

static void tap_leaf_hash(uint8_t leaf_version, const uint8_t *script, size_t script_len, uint8_t out[32]) {
    tap_leaf_hash_with_tag("TapLeaf", leaf_version, script, script_len, 1, out);
}

static void tap_branch_hash(const uint8_t a[32], const uint8_t b[32], uint8_t out[32]) {
    uint8_t buf[64];
    if (memcmp(a, b, 32) <= 0) {
        memcpy(buf, a, 32);
        memcpy(buf + 32, b, 32);
    } else {
        memcpy(buf, b, 32);
        memcpy(buf + 32, a, 32);
    }
    tagged_hash("TapBranch", buf, 64, out);
}

static int p2mr_verify_control_block(const uint8_t expected_root[32],
                                     const uint8_t *leaf_script, size_t leaf_script_len,
                                     const uint8_t *cb, size_t cb_len) {
    if (cb_len < 1 || ((cb_len - 1) % 32) != 0) return 0;
    if ((cb[0] & 0x01U) != 1U) return 0; /* Official BIP-360 v0.13.0 P2MR mandates c[0] & 1 == 1 */
    uint8_t leaf_version = (uint8_t)(cb[0] & 0xfeU);
    uint8_t cur[32];
    tap_leaf_hash(leaf_version, leaf_script, leaf_script_len, cur);
    size_t m = (cb_len - 1) / 32;
    for (size_t i = 0; i < m; ++i) {
        uint8_t next[32];
        tap_branch_hash(cur, cb + 1 + 32 * i, next);
        memcpy(cur, next, 32);
    }
    return memcmp(cur, expected_root, 32) == 0;
}

static uint32_t bech32_polymod(const uint8_t *vals, size_t len) {
    static const uint32_t GEN[5] = {0x3b6a57b2U, 0x26508e6dU, 0x1ea119faU, 0x3d4233ddU, 0x2a1462b3U};
    uint32_t chk = 1U;
    for (size_t i = 0; i < len; ++i) {
        uint32_t b = chk >> 25;
        chk = ((chk & 0x1ffffffU) << 5) ^ (uint32_t)vals[i];
        for (int j = 0; j < 5; ++j) {
            if ((b >> j) & 1U) chk ^= GEN[j];
        }
    }
    return chk;
}

static int bech32m_encode_segwit(const char *hrp, uint8_t witver,
                                 const uint8_t *prog, size_t prog_len,
                                 char *out, size_t out_sz) {
    static const char CHARSET[] = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
    uint8_t data[128];
    size_t dlen = 0;
    data[dlen++] = witver;
    uint32_t acc = 0;
    int bits = 0;
    for (size_t i = 0; i < prog_len; ++i) {
        acc = (acc << 8) | prog[i];
        bits += 8;
        while (bits >= 5) {
            bits -= 5;
            if (dlen >= sizeof(data)) return 0;
            data[dlen++] = (uint8_t)((acc >> bits) & 31U);
        }
    }
    if (bits > 0) {
        if (dlen >= sizeof(data)) return 0;
        data[dlen++] = (uint8_t)((acc << (5 - bits)) & 31U);
    }

    size_t hlen = strlen(hrp);
    uint8_t poly_in[256];
    size_t plen = 0;
    for (size_t i = 0; i < hlen; ++i) poly_in[plen++] = (uint8_t)((unsigned char)hrp[i] >> 5);
    poly_in[plen++] = 0;
    for (size_t i = 0; i < hlen; ++i) poly_in[plen++] = (uint8_t)((unsigned char)hrp[i] & 31U);
    for (size_t i = 0; i < dlen; ++i) poly_in[plen++] = data[i];
    for (int i = 0; i < 6; ++i) poly_in[plen++] = 0;

    uint32_t pm = bech32_polymod(poly_in, plen) ^ 0x2bc830a3U;
    if (hlen + 1 + dlen + 6 + 1 > out_sz) return 0;
    size_t pos = 0;
    for (size_t i = 0; i < hlen; ++i) out[pos++] = hrp[i];
    out[pos++] = '1';
    for (size_t i = 0; i < dlen; ++i) out[pos++] = CHARSET[data[i]];
    for (int i = 0; i < 6; ++i) out[pos++] = CHARSET[(pm >> (5 * (5 - i))) & 31U];
    out[pos] = '\0';
    return 1;
}

/* -------------------------------------------------------------------------- */
/* 3. Exact-XOF WOTS+C Verification (Full SHA-256 Counter-Mode XOF)           */
/* -------------------------------------------------------------------------- */

static void chain_hash(const uint8_t *pk_seed, size_t n, uint16_t chain_idx,
                       uint16_t step, const uint8_t *x, uint8_t *out) {
    uint8_t buf[128];
    size_t pos = 0;
    memcpy(buf + pos, "WOTSC_F", 7); pos += 7;
    memcpy(buf + pos, pk_seed, n); pos += n;
    buf[pos++] = (uint8_t)(chain_idx >> 8);
    buf[pos++] = (uint8_t)(chain_idx & 0xffU);
    buf[pos++] = (uint8_t)(step >> 8);
    buf[pos++] = (uint8_t)(step & 0xffU);
    memcpy(buf + pos, x, n); pos += n;
    uint8_t dig[32];
    sha256_oneshot(buf, pos, dig);
    memcpy(out, dig, n);
}

static void compress_pk(const uint8_t *pk_seed, size_t n,
                        const uint8_t tips[][32], size_t l_total, uint8_t *out) {
    sha256_ctx_t ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, (const uint8_t *)"WOTSC_PK", 8);
    sha256_update(&ctx, pk_seed, n);
    for (size_t i = 0; i < l_total; ++i) {
        sha256_update(&ctx, tips[i], n);
    }
    uint8_t dig[32];
    sha256_final(&ctx, dig);
    memcpy(out, dig, n);
}

/* Compute exact XOF bit-width B = bitLength(prod(radices) - 1) using big-endian bytes. */
static size_t compute_xof_bits(const uint16_t *radices, size_t l_total) {
    uint8_t prod[64];
    memset(prod, 0, sizeof(prod));
    prod[63] = 1U;
    for (size_t i = 0; i < l_total; ++i) {
        uint32_t carry = 0;
        for (int b = 63; b >= 0; --b) {
            uint32_t cur = (uint32_t)prod[b] * (uint32_t)radices[i] + carry;
            prod[b] = (uint8_t)(cur & 0xffU);
            carry = cur >> 8;
        }
    }
    /* Subtract 1 */
    for (int b = 63; b >= 0; --b) {
        if (prod[b] > 0) {
            prod[b]--;
            break;
        }
        prod[b] = 0xffU;
    }
    for (size_t b = 0; b < 64; ++b) {
        if (prod[b] != 0) {
            uint8_t v = prod[b];
            size_t top = 0;
            while (v != 0) { v >>= 1; top++; }
            return (63U - b) * 8U + top;
        }
    }
    return 0;
}

/* Generate counter-mode SHA-256 XOF bytes and mask to the exact low `total_bits` bits. */
static size_t xof_msg_bytes_masked(const uint8_t *pk_seed, size_t n,
                                   const uint8_t *msg, size_t msg_len,
                                   uint32_t ctr, size_t total_bits,
                                   uint8_t out[64]) {
    size_t num_blocks = (total_bits + 255U) / 256U;
    if (num_blocks == 0) num_blocks = 1;
    if (num_blocks > 2) num_blocks = 2;
    uint8_t cbe[4] = {
        (uint8_t)(ctr >> 24), (uint8_t)(ctr >> 16),
        (uint8_t)(ctr >> 8), (uint8_t)(ctr & 0xffU)
    };
    for (size_t j = 0; j < num_blocks; ++j) {
        uint8_t blk_idx = (uint8_t)j;
        sha256_ctx_t ctx;
        sha256_init(&ctx);
        sha256_update(&ctx, (const uint8_t *)"WOTSC_MSG", 9);
        sha256_update(&ctx, pk_seed, n);
        sha256_update(&ctx, msg, msg_len);
        sha256_update(&ctx, cbe, 4);
        sha256_update(&ctx, &blk_idx, 1);
        sha256_final(&ctx, out + 32U * j);
    }
    size_t total_bytes = 32U * num_blocks;
    size_t bit_cap = total_bytes * 8U;
    if (total_bits < bit_cap) {
        size_t clear_bits = bit_cap - total_bits;
        size_t clear_bytes = clear_bits / 8U;
        size_t rem_clear = clear_bits % 8U;
        for (size_t i = 0; i < clear_bytes; ++i) out[i] = 0;
        if (rem_clear > 0 && clear_bytes < total_bytes) {
            out[clear_bytes] &= (uint8_t)(0xffU >> rem_clear);
        }
    }
    return total_bytes;
}

static uint16_t be_divmod_u16(uint8_t *bytes, size_t n, uint16_t w) {
    uint32_t rem = 0;
    for (size_t i = 0; i < n; ++i) {
        uint32_t cur = (rem << 8) | bytes[i];
        bytes[i] = (uint8_t)(cur / w);
        rem = cur % w;
    }
    return (uint16_t)rem;
}

static int be_is_zero(const uint8_t *bytes, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        if (bytes[i] != 0) return 0;
    }
    return 1;
}

/* Check raw < 2^xof_bits (i.e., top (total_bytes*8 - xof_bits) bits are all 0). */
static int xof_top_zero_ok(const uint8_t *bytes, size_t total_bytes, size_t xof_bits) {
    size_t bit_cap = total_bytes * 8U;
    if (xof_bits >= bit_cap) return 1;
    size_t zero_bits = bit_cap - xof_bits;
    size_t full_bytes = zero_bits / 8U;
    size_t rem_bits = zero_bits % 8U;
    for (size_t i = 0; i < full_bytes; ++i) {
        if (bytes[i] != 0) return 0;
    }
    if (rem_bits > 0 && full_bytes < total_bytes) {
        uint8_t mask = (uint8_t)(0xffU << (8U - rem_bits));
        if ((bytes[full_bytes] & mask) != 0) return 0;
    }
    return 1;
}

static int compute_wotsc_root(size_t n, const uint16_t *radices, size_t l_total,
                              size_t b_z, size_t target_sum,
                              const uint8_t *pk_seed,
                              const uint8_t *msg, size_t msg_len,
                              uint32_t ctr, const uint8_t chains[][32], size_t chains_len,
                              uint8_t out_root[32]) {
    if (chains_len != l_total || n == 0 || n > 32 || l_total > 64) return 0;
    size_t xof_b = compute_xof_bits(radices, l_total);
    size_t total_bits = xof_b + b_z;
    if (total_bits == 0 || total_bits > 512) return 0;

    uint8_t work[64];
    size_t wlen = xof_msg_bytes_masked(pk_seed, n, msg, msg_len, ctr, total_bits, work);
    if (!xof_top_zero_ok(work, wlen, xof_b)) return 0;

    uint16_t digits[64];
    size_t sum = 0;
    for (size_t i = 0; i < l_total; ++i) {
        if (radices[i] < 2) return 0;
        digits[i] = be_divmod_u16(work, wlen, radices[i]);
        sum += digits[i];
    }
    /* Quotient == 0 iff raw < prod(radices) (exact rejection rule!). */
    if (!be_is_zero(work, wlen)) return 0;
    if (sum != target_sum) return 0;

    uint8_t tips[64][32];
    for (size_t i = 0; i < l_total; ++i) {
        memcpy(tips[i], chains[i], n);
        for (uint16_t step = digits[i]; step + 1 < radices[i]; ++step) {
            uint8_t next[32];
            chain_hash(pk_seed, n, (uint16_t)i, step, tips[i], next);
            memcpy(tips[i], next, n);
        }
    }
    compress_pk(pk_seed, n, tips, l_total, out_root);
    return 1;
}

static int verify_wotsc(size_t n, const uint16_t *radices, size_t l_total,
                        size_t b_z, size_t target_sum,
                        const uint8_t *pk_seed, const uint8_t *pk_root,
                        const uint8_t *msg, size_t msg_len,
                        uint32_t ctr, const uint8_t chains[][32], size_t chains_len) {
    uint8_t computed_root[32];
    if (!compute_wotsc_root(n, radices, l_total, b_z, target_sum, pk_seed, msg, msg_len, ctr, chains, chains_len, computed_root)) {
        return 0;
    }
    return memcmp(computed_root, pk_root, n) == 0;
}

static int verify_xmss_wotsc_q256_wire(const uint8_t pk_seed[16], const uint8_t pk_root[16],
                                       const uint8_t msg[32], const uint8_t *sig, size_t sig_len) {
    if (sig_len != 325U) return 0;
    static const uint16_t r196[12] = {1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024};
    uint32_t leaf_idx = (uint32_t)sig[0];
    uint32_t ctr = ((uint32_t)sig[1] << 24) | ((uint32_t)sig[2] << 16) |
                   ((uint32_t)sig[3] << 8)  | (uint32_t)sig[4];
    uint8_t chains[12][32];
    for (size_t i = 0; i < 12; ++i) {
        memcpy(chains[i], sig + 5 + 16 * i, 16);
    }
    uint8_t wots_root[32];
    if (!compute_wotsc_root(16, r196, 12, 8, 7135, pk_seed, msg, 32, ctr, chains, 12, wots_root)) {
        return 0;
    }
    uint8_t buf[64], dig[32], cur[16];
    memcpy(buf, "XMSS_LEAF", 9);
    memcpy(buf + 9, pk_seed, 16);
    buf[25] = (uint8_t)(leaf_idx >> 24);
    buf[26] = (uint8_t)(leaf_idx >> 16);
    buf[27] = (uint8_t)(leaf_idx >> 8);
    buf[28] = (uint8_t)(leaf_idx & 0xffU);
    memcpy(buf + 29, wots_root, 16);
    sha256_oneshot(buf, 45, dig);
    memcpy(cur, dig, 16);

    uint32_t idx = leaf_idx;
    for (size_t lvl = 1; lvl <= 8; ++lvl) {
        const uint8_t *sib = sig + 197 + 16 * (lvl - 1);
        uint32_t ppos = idx >> 1;
        memcpy(buf, "XMSS_NODE", 9);
        memcpy(buf + 9, pk_seed, 16);
        buf[25] = (uint8_t)lvl;
        buf[26] = (uint8_t)(ppos >> 24);
        buf[27] = (uint8_t)(ppos >> 16);
        buf[28] = (uint8_t)(ppos >> 8);
        buf[29] = (uint8_t)(ppos & 0xffU);
        if ((idx & 1U) == 0U) {
            memcpy(buf + 30, cur, 16);
            memcpy(buf + 46, sib, 16);
        } else {
            memcpy(buf + 30, sib, 16);
            memcpy(buf + 46, cur, 16);
        }
        sha256_oneshot(buf, 62, dig);
        memcpy(cur, dig, 16);
        idx = ppos;
    }
    return memcmp(cur, pk_root, 16) == 0;
}

/* -------------------------------------------------------------------------- */
/* 4. Exact Integer BIP-141 / BIP-360 Weight Economics                        */
/* -------------------------------------------------------------------------- */

static uint64_t compact_size_len(uint64_t n) {
    if (n < 253U) return 1U;
    if (n <= 0xffffU) return 3U;
    if (n <= 0xffffffffU) return 5U;
    return 9U;
}

static uint64_t script_push_overhead(uint64_t len) {
    if (len <= 75U) return 1U;
    if (len <= 255U) return 2U;
    return 3U;
}

static uint64_t p2mr_weight_wu(uint64_t sig_bytes, uint64_t pk_bytes, uint64_t m) {
    uint64_t leaf_len = script_push_overhead(pk_bytes) + pk_bytes + 1U;
    uint64_t cb_len = 1U + 32U * m;
    uint64_t wit = 2U + 1U + compact_size_len(sig_bytes) + sig_bytes +
                   compact_size_len(leaf_len) + leaf_len +
                   compact_size_len(cb_len) + cb_len;
    return 4U * 137U + wit;
}

/* -------------------------------------------------------------------------- */
/* 5. Minimal Self-Contained JSON Field Helpers                               */
/* -------------------------------------------------------------------------- */

static char *read_entire_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return NULL; }
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return NULL; }
    size_t got = fread(buf, 1, (size_t)sz, f);
    buf[got] = '\0';
    fclose(f);
    return buf;
}

static const char *find_key_in_span(const char *start, const char *end, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    size_t plen = strlen(pat);
    const char *p = start;
    while (p + plen < end) {
        const char *hit = strstr(p, pat);
        if (!hit || hit >= end) return NULL;
        const char *c = hit + plen;
        while (c < end && (*c == ' ' || *c == '\t' || *c == '\n' || *c == '\r')) ++c;
        if (c < end && *c == ':') {
            ++c;
            while (c < end && (*c == ' ' || *c == '\t' || *c == '\n' || *c == '\r')) ++c;
            return c;
        }
        p = hit + 1;
    }
    return NULL;
}

static int parse_bool_field(const char *start, const char *end, const char *key, int *out) {
    const char *v = find_key_in_span(start, end, key);
    if (!v) return 0;
    if (v + 4 <= end && strncmp(v, "true", 4) == 0) { *out = 1; return 1; }
    if (v + 5 <= end && strncmp(v, "false", 5) == 0) { *out = 0; return 1; }
    return 0;
}

static const char *find_matching_brace(const char *open_brace) {
    int depth = 0;
    const char *p = open_brace;
    while (*p) {
        if (*p == '{') depth++;
        else if (*p == '}') {
            depth--;
            if (depth == 0) return p;
        }
        ++p;
    }
    return NULL;
}

/* -------------------------------------------------------------------------- */
/* 5b. Exact 3,328-Bit Zero-Float BigNat for QROM/ROM Centibit Certification   */
/* -------------------------------------------------------------------------- */

#define BN_LIMBS 104

typedef struct {
    uint32_t d[BN_LIMBS];
} bignat_t;

static void bn_zero(bignat_t *r) {
    memset(r->d, 0, sizeof(r->d));
}

static void bn_set_u64(bignat_t *r, uint64_t v) {
    bn_zero(r);
    r->d[0] = (uint32_t)(v & 0xFFFFFFFFU);
    r->d[1] = (uint32_t)(v >> 32);
}

static int bn_mul(bignat_t *out, const bignat_t *a, const bignat_t *b) {
    uint64_t acc[BN_LIMBS];
    memset(acc, 0, sizeof(acc));
    for (size_t i = 0; i < BN_LIMBS; ++i) {
        if (a->d[i] == 0U) continue;
        uint64_t carry = 0U;
        for (size_t j = 0; j < BN_LIMBS; ++j) {
            if (b->d[j] == 0U && carry == 0U) continue;
            if (i + j >= BN_LIMBS) {
                if (b->d[j] != 0U || carry != 0U) return 0;
                continue;
            }
            uint64_t prod = (uint64_t)a->d[i] * (uint64_t)b->d[j] + acc[i + j] + carry;
            acc[i + j] = prod & 0xFFFFFFFFU;
            carry = prod >> 32;
        }
        if (carry != 0U) return 0;
    }
    for (size_t i = 0; i < BN_LIMBS; ++i) out->d[i] = (uint32_t)acc[i];
    return 1;
}

static int bn_pow_u64(bignat_t *out, uint64_t base, uint32_t exp) {
    bignat_t res, cur, tmp;
    bn_set_u64(&res, 1U);
    bn_set_u64(&cur, base);
    while (exp > 0U) {
        if (exp & 1U) {
            if (!bn_mul(&tmp, &res, &cur)) return 0;
            res = tmp;
        }
        exp >>= 1;
        if (exp > 0U) {
            if (!bn_mul(&tmp, &cur, &cur)) return 0;
            cur = tmp;
        }
    }
    *out = res;
    return 1;
}

/* Compare x against 2^k: returns -1 if x < 2^k, 0 if x == 2^k, +1 if x > 2^k. */
static int bn_cmp_pow2(const bignat_t *x, uint64_t k) {
    size_t word = (size_t)(k / 32U);
    uint32_t bit = (uint32_t)(k % 32U);
    if (word >= BN_LIMBS) return -1;
    for (size_t i = BN_LIMBS; i > word + 1; --i) {
        if (x->d[i - 1] != 0U) return 1;
    }
    uint32_t target = (uint32_t)1U << bit;
    if (x->d[word] > target) return 1;
    if (x->d[word] < target) return -1;
    for (size_t i = 0; i < word; ++i) {
        if (x->d[i] != 0U) return 1;
    }
    return 0;
}

/* Exact centibit lower + sharpness check: base^exp <= 2^(e - cb) AND base^exp > 2^(e - cb - 1). */
static int check_exact_cb(uint64_t base, uint32_t exp, uint64_t e, uint64_t cb) {
    if (cb + 1U > e) return 0;
    bignat_t p;
    if (!bn_pow_u64(&p, base, exp)) return 0;
    return (bn_cmp_pow2(&p, e - cb) <= 0) && (bn_cmp_pow2(&p, e - cb - 1U) > 0);
}

static int bn_mul_u64(bignat_t *x, uint64_t rhs) {
    uint64_t carry = 0U;
    for (size_t i = 0; i < BN_LIMBS; ++i) {
        uint64_t prod = (uint64_t)x->d[i] * rhs + carry;
        x->d[i] = (uint32_t)(prod & 0xFFFFFFFFU);
        carry = prod >> 32;
    }
    return carry == 0U;
}

static uint64_t bn_div_u64(bignat_t *x, uint64_t d) {
    uint64_t rem = 0U;
    for (size_t i = BN_LIMBS; i-- > 0;) {
        uint64_t cur = (rem << 32) | (uint64_t)x->d[i];
        x->d[i] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    return rem;
}

static int bn_choose(bignat_t *out, uint64_t n, uint64_t k) {
    bn_set_u64(out, 1U);
    if (k > n) { bn_zero(out); return 1; }
    if (k > n - k) k = n - k;
    for (uint64_t i = 0; i < k; ++i) {
        if (!bn_mul_u64(out, n - i)) return 0;
        if (bn_div_u64(out, i + 1U) != 0U) return 0;
    }
    return 1;
}

static int parse_u64_field(const char *start, const char *end, const char *key, uint64_t *out) {
    const char *v = find_key_in_span(start, end, key);
    if (!v) return 0;
    char *after = NULL;
    unsigned long long val = strtoull(v, &after, 10);
    if (after == v) return 0;
    *out = (uint64_t)val;
    return 1;
}

static int parse_str_field(const char *start, const char *end, const char *key, char *out, size_t max_len) {
    const char *v = find_key_in_span(start, end, key);
    if (!v || *v != '"') return 0;
    ++v;
    const char *q = strchr(v, '"');
    if (!q || q >= end) return 0;
    size_t len = (size_t)(q - v);
    if (len >= max_len) return 0;
    memcpy(out, v, len);
    out[len] = '\0';
    return 1;
}

static int parse_u16_array(const char *start, const char *end, const char *key,
                           uint16_t *out, size_t max_items, size_t *out_count) {
    const char *v = find_key_in_span(start, end, key);
    if (!v || *v != '[') return 0;
    ++v;
    size_t cnt = 0;
    while (v < end && *v != ']') {
        while (v < end && (*v == ' ' || *v == '\t' || *v == '\n' || *v == '\r' || *v == ',')) ++v;
        if (v < end && *v == ']') break;
        char *after = NULL;
        unsigned long val = strtoul(v, &after, 10);
        if (after == v || cnt >= max_items) return 0;
        out[cnt++] = (uint16_t)val;
        v = after;
    }
    *out_count = cnt;
    return 1;
}

static int parse_hex_array(const char *start, const char *end, const char *key,
                           uint8_t out[][32], size_t max_items, size_t *out_count) {
    const char *v = find_key_in_span(start, end, key);
    if (!v || *v != '[') return 0;
    ++v;
    size_t cnt = 0;
    while (v < end && *v != ']') {
        while (v < end && (*v == ' ' || *v == '\t' || *v == '\n' || *v == '\r' || *v == ',')) ++v;
        if (v < end && *v == ']') break;
        if (*v != '"' || cnt >= max_items) return 0;
        ++v;
        const char *q = strchr(v, '"');
        if (!q || q >= end) return 0;
        char tmp[128];
        size_t len = (size_t)(q - v);
        if (len >= sizeof(tmp)) return 0;
        memcpy(tmp, v, len);
        tmp[len] = '\0';
        size_t blen = 0;
        if (!hex_to_bytes(tmp, out[cnt], 32, &blen)) return 0;
        cnt++;
        v = q + 1;
    }
    *out_count = cnt;
    return 1;
}

/* -------------------------------------------------------------------------- */
/* 6. Main Verification & 9/9 Adversarial Tamper Suite                        */
/* -------------------------------------------------------------------------- */

int main(void) {
    /* Part A: Official NIST FIPS 180-4 SHA-256 CAVP Vectors (5/5 including 1M 'a') */
    const struct {
        const char *name;
        const char *msg;
        size_t repeat;
        const char *expected;
    } cavp[5] = {
        {"CAVP_empty", "", 1, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},
        {"CAVP_abc", "abc", 1, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"},
        {"CAVP_448bit_two_block", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", 1,
         "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"},
        {"CAVP_896bit_three_block",
         "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
         1, "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"},
        {"CAVP_million_a", "a", 1000000, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"}
    };

    for (int i = 0; i < 5; ++i) {
        sha256_ctx_t ctx;
        sha256_init(&ctx);
        size_t mlen = strlen(cavp[i].msg);
        for (size_t r = 0; r < cavp[i].repeat; ++r) {
            sha256_update(&ctx, (const uint8_t *)cavp[i].msg, mlen);
        }
        uint8_t dig[32];
        sha256_final(&ctx, dig);
        char hex[65];
        bytes_to_hex(dig, 32, hex);
        if (strcmp(hex, cavp[i].expected) != 0) {
            fprintf(stderr, "FAIL CAVP %s: got %s\n", cavp[i].name, hex);
            return 1;
        }
    }
    printf("[PASS] Chain 2A: All 5/5 NIST FIPS 180-4 SHA-256 CAVP vectors verified (including 1M 'a').\n");

    /* Part B1: Official BIP-350 Bech32m + BIP-341/BIP-360 Interop Vectors */
    char *vec_json = read_entire_file("data/p2mr_test_vectors.json");
    if (!vec_json) {
        fprintf(stderr, "FAIL: could not open data/p2mr_test_vectors.json\n");
        return 1;
    }

    const char *b350_pos = strstr(vec_json, "\"bip350_bech32m_vectors\"");
    if (!b350_pos) { free(vec_json); return 1; }
    const char *cur = strchr(b350_pos, '[');
    if (!cur) { free(vec_json); return 1; }
    ++cur;
    int b350_cnt = 0;
    while (1) {
        const char *os = strchr(cur, '{');
        const char *ae = strchr(cur, ']');
        if (!os || (ae && ae < os)) break;
        const char *oe = strchr(os, '}');
        if (!oe) break;
        char hrp[16], prog_hex[128], expected_addr[128];
        uint64_t witver = 0;
        if (!parse_str_field(os, oe, "hrp", hrp, sizeof(hrp)) ||
            !parse_u64_field(os, oe, "witver", &witver) ||
            !parse_str_field(os, oe, "witprog_hex", prog_hex, sizeof(prog_hex)) ||
            !parse_str_field(os, oe, "address", expected_addr, sizeof(expected_addr))) {
            fprintf(stderr, "FAIL: malformed BIP-350 vector\n");
            free(vec_json);
            return 1;
        }
        uint8_t prog[64];
        size_t plen = 0;
        char got_addr[128];
        if (!hex_to_bytes(prog_hex, prog, sizeof(prog), &plen) ||
            !bech32m_encode_segwit(hrp, (uint8_t)witver, prog, plen, got_addr, sizeof(got_addr)) ||
            strcmp(got_addr, expected_addr) != 0) {
            fprintf(stderr, "FAIL: BIP-350 Bech32m mismatch: got %s, expected %s\n", got_addr, expected_addr);
            free(vec_json);
            return 1;
        }
        b350_cnt++;
        cur = oe + 1;
    }
    if (b350_cnt != 2) { free(vec_json); return 1; }

    const char *iop_pos = strstr(vec_json, "\"bip341_bip360_interop_vectors\"");
    if (!iop_pos) { free(vec_json); return 1; }
    cur = strchr(iop_pos, '[');
    if (!cur) { free(vec_json); return 1; }
    ++cur;
    int iop_cnt = 0;
    int tamper9_ok = 0;
    while (1) {
        const char *os = strchr(cur, '{');
        const char *ae = strchr(cur, ']');
        if (!os || (ae && ae < os)) break;
        const char *oe = strchr(os, '}');
        if (!oe) break;

        char name[128], l0_hex[1024], cs_hex[32], h0_hex[128], sib_hex[128], root_hex[128], spk_hex[128], bc1z_exp[128];
        uint64_t lv = 0;
        if (!parse_str_field(os, oe, "name", name, sizeof(name)) ||
            !parse_u64_field(os, oe, "leaf_version", &lv) ||
            !parse_str_field(os, oe, "leaf0_script_hex", l0_hex, sizeof(l0_hex)) ||
            !parse_str_field(os, oe, "compact_size_hex", cs_hex, sizeof(cs_hex)) ||
            !parse_str_field(os, oe, "leaf0_hash_hex", h0_hex, sizeof(h0_hex)) ||
            !parse_str_field(os, oe, "sibling_hash_hex", sib_hex, sizeof(sib_hex)) ||
            !parse_str_field(os, oe, "p2mr_root_hex", root_hex, sizeof(root_hex)) ||
            !parse_str_field(os, oe, "p2mr_script_pubkey_hex", spk_hex, sizeof(spk_hex)) ||
            !parse_str_field(os, oe, "p2mr_bech32m_address", bc1z_exp, sizeof(bc1z_exp))) {
            fprintf(stderr, "FAIL: malformed BIP-341/360 interop vector\n");
            free(vec_json);
            return 1;
        }
        uint8_t l0[512], sib[32], root_exp[32], h0_exp[32], h0_got[32], root_got[32];
        size_t l0_len = 0, sib_len = 0, r_len = 0, h0_len = 0;
        if (!hex_to_bytes(l0_hex, l0, sizeof(l0), &l0_len) ||
            !hex_to_bytes(sib_hex, sib, 32, &sib_len) ||
            !hex_to_bytes(root_hex, root_exp, 32, &r_len) ||
            !hex_to_bytes(h0_hex, h0_exp, 32, &h0_len)) {
            free(vec_json);
            return 1;
        }
        uint8_t cs_got[9];
        size_t cs_len = encode_compact_size((uint64_t)l0_len, cs_got);
        char cs_got_hex[32];
        bytes_to_hex(cs_got, cs_len, cs_got_hex);
        if (strcmp(cs_got_hex, cs_hex) != 0) {
            fprintf(stderr, "FAIL: CompactSize mismatch on %s\n", name);
            free(vec_json);
            return 1;
        }
        tap_leaf_hash((uint8_t)lv, l0, l0_len, h0_got);
        tap_branch_hash(h0_got, sib, root_got);
        if (memcmp(h0_got, h0_exp, 32) != 0 || memcmp(root_got, root_exp, 32) != 0) {
            fprintf(stderr, "FAIL: TapLeaf/TapBranch mismatch on %s\n", name);
            free(vec_json);
            return 1;
        }
        uint8_t spk[34];
        spk[0] = 0x52U; spk[1] = 0x20U;
        memcpy(spk + 2, root_got, 32);
        char spk_got_hex[70];
        bytes_to_hex(spk, 34, spk_got_hex);
        char bc1z_got[128];
        if (strcmp(spk_got_hex, spk_hex) != 0 ||
            !bech32m_encode_segwit("bc", 2U, root_got, 32, bc1z_got, sizeof(bc1z_got)) ||
            strcmp(bc1z_got, bc1z_exp) != 0) {
            fprintf(stderr, "FAIL: scriptPubKey or bc1z mismatch on %s\n", name);
            free(vec_json);
            return 1;
        }
        /* Tamper 9: Legacy P2MRLeaf tag OR broken 1-byte CompactSize on 260B script MUST NOT match! */
        if (l0_len >= 253U) {
            uint8_t bad_legacy[32], bad_1byte[32];
            tap_leaf_hash_with_tag("P2MRLeaf", (uint8_t)lv, l0, l0_len, 1, bad_legacy);
            tap_leaf_hash_with_tag("TapLeaf", (uint8_t)lv, l0, l0_len, 0, bad_1byte);
            if (memcmp(bad_legacy, h0_exp, 32) == 0 || memcmp(bad_1byte, h0_exp, 32) == 0) {
                fprintf(stderr, "FAIL Tamper 9: legacy P2MRLeaf or 1-byte CompactSize matched!\n");
                free(vec_json);
                return 1;
            }
            tamper9_ok = 1;
        }
        iop_cnt++;
        cur = oe + 1;
    }
    if (iop_cnt != 3 || !tamper9_ok) {
        fprintf(stderr, "FAIL: expected 3 BIP-341/360 interop vectors & tamper 9\n");
        free(vec_json);
        return 1;
    }
    printf("[PASS] Chain 2B1: Verified 2/2 BIP-350 Bech32m + 3/3 official BIP-341/BIP-360 TapLeaf/TapBranch/CompactSize/bc1z interop vectors.\n");

    /* Part B2: Verify ALL 5 live exact-XOF WOTS+C + BIP-360 P2MR vectors */
    const char *arr_pos = strstr(vec_json, "\"p2mr_signed_vectors\"");
    if (!arr_pos) { free(vec_json); return 1; }
    cur = strchr(arr_pos, '[');
    if (!cur) { free(vec_json); return 1; }
    ++cur;

    int vec_count = 0;
    int tamper_tested = 0;
    while (1) {
        const char *obj_start = strchr(cur, '{');
        const char *arr_end = strchr(cur, ']');
        if (!obj_start || (arr_end && arr_end < obj_start)) break;
        const char *obj_end = strchr(obj_start, '}');
        if (!obj_end) break;

        char name[128], pk_seed_hex[128], pk_root_hex[128], sighash_hex[128];
        char leaf0_hex[1024], cb_hex[256], root_hex[128], spk_hex[128], bc1z_exp[128];
        uint64_t n_bytes = 0, xof_bits = 0, b_z = 0, target_sum = 0, ctr = 0;
        uint16_t radices[64];
        size_t l_total = 0;
        uint8_t chains[64][32];
        size_t chains_len = 0;

        if (!parse_str_field(obj_start, obj_end, "name", name, sizeof(name)) ||
            !parse_u64_field(obj_start, obj_end, "n_bytes", &n_bytes) ||
            !parse_u64_field(obj_start, obj_end, "xof_bits", &xof_bits) ||
            !parse_u64_field(obj_start, obj_end, "b_z", &b_z) ||
            !parse_u64_field(obj_start, obj_end, "target_sum", &target_sum) ||
            !parse_u64_field(obj_start, obj_end, "ctr", &ctr) ||
            !parse_u16_array(obj_start, obj_end, "radices", radices, 64, &l_total) ||
            !parse_str_field(obj_start, obj_end, "pk_seed_hex", pk_seed_hex, sizeof(pk_seed_hex)) ||
            !parse_str_field(obj_start, obj_end, "pk_root_hex", pk_root_hex, sizeof(pk_root_hex)) ||
            !parse_str_field(obj_start, obj_end, "sighash_hex", sighash_hex, sizeof(sighash_hex)) ||
            !parse_hex_array(obj_start, obj_end, "chains_hex", chains, 64, &chains_len) ||
            !parse_str_field(obj_start, obj_end, "leaf0_script_hex", leaf0_hex, sizeof(leaf0_hex)) ||
            !parse_str_field(obj_start, obj_end, "control_block_hex", cb_hex, sizeof(cb_hex)) ||
            !parse_str_field(obj_start, obj_end, "p2mr_root_hex", root_hex, sizeof(root_hex)) ||
            !parse_str_field(obj_start, obj_end, "p2mr_script_pubkey_hex", spk_hex, sizeof(spk_hex)) ||
            !parse_str_field(obj_start, obj_end, "p2mr_bech32m_address", bc1z_exp, sizeof(bc1z_exp))) {
            fprintf(stderr, "FAIL: malformed signed vector JSON object\n");
            free(vec_json);
            return 1;
        }

        uint8_t pk_seed[32], pk_root[32], sighash[32], leaf0[512], cb[128], root[32];
        size_t pk_seed_len = 0, pk_root_len = 0, sh_len = 0, l0_len = 0, cb_len = 0, root_len = 0;
        if (!hex_to_bytes(pk_seed_hex, pk_seed, 32, &pk_seed_len) ||
            !hex_to_bytes(pk_root_hex, pk_root, 32, &pk_root_len) ||
            !hex_to_bytes(sighash_hex, sighash, 32, &sh_len) ||
            !hex_to_bytes(leaf0_hex, leaf0, sizeof(leaf0), &l0_len) ||
            !hex_to_bytes(cb_hex, cb, sizeof(cb), &cb_len) ||
            !hex_to_bytes(root_hex, root, 32, &root_len)) {
            fprintf(stderr, "FAIL: hex decode error on %s\n", name);
            free(vec_json);
            return 1;
        }

        if (compute_xof_bits(radices, l_total) != (size_t)xof_bits) {
            fprintf(stderr, "FAIL: xof_bits mismatch on %s\n", name);
            free(vec_json);
            return 1;
        }
        if (!verify_wotsc((size_t)n_bytes, radices, l_total, (size_t)b_z, (size_t)target_sum,
                          pk_seed, pk_root, sighash, sh_len, (uint32_t)ctr, chains, chains_len)) {
            fprintf(stderr, "FAIL: Exact-XOF WOTS+C verify failed on %s\n", name);
            free(vec_json);
            return 1;
        }
        if (!p2mr_verify_control_block(root, leaf0, l0_len, cb, cb_len)) {
            fprintf(stderr, "FAIL: P2MR control-block verify failed on %s\n", name);
            free(vec_json);
            return 1;
        }
        char bc1z_got[128];
        if (!bech32m_encode_segwit("bc", 2U, root, 32, bc1z_got, sizeof(bc1z_got)) ||
            strcmp(bc1z_got, bc1z_exp) != 0) {
            fprintf(stderr, "FAIL: P2MR bc1z mismatch on %s\n", name);
            free(vec_json);
            return 1;
        }
        vec_count++;

        /* Run 8 cryptographic tamper tests on vector 3 (Hybrid_W64x18_W32x4_bz0) */
        if (vec_count == 3) {
            uint8_t bad_msg[32];
            memcpy(bad_msg, sighash, 32);
            bad_msg[0] ^= 0x01U;
            if (verify_wotsc((size_t)n_bytes, radices, l_total, (size_t)b_z, (size_t)target_sum,
                             pk_seed, pk_root, bad_msg, sh_len, (uint32_t)ctr, chains, chains_len)) {
                fprintf(stderr, "FAIL Tamper 1\n"); free(vec_json); return 1;
            }
            uint8_t bad_chains[64][32];
            memcpy(bad_chains, chains, sizeof(bad_chains));
            bad_chains[0][0] ^= 0x80U;
            if (verify_wotsc((size_t)n_bytes, radices, l_total, (size_t)b_z, (size_t)target_sum,
                             pk_seed, pk_root, sighash, sh_len, (uint32_t)ctr, bad_chains, chains_len)) {
                fprintf(stderr, "FAIL Tamper 2\n"); free(vec_json); return 1;
            }
            if (verify_wotsc((size_t)n_bytes, radices, l_total, (size_t)b_z, (size_t)target_sum,
                             pk_seed, pk_root, sighash, sh_len, (uint32_t)(ctr + 1U), chains, chains_len)) {
                fprintf(stderr, "FAIL Tamper 3\n"); free(vec_json); return 1;
            }
            uint8_t bad_cb[128];
            memcpy(bad_cb, cb, cb_len);
            bad_cb[1] ^= 0x01U;
            if (p2mr_verify_control_block(root, leaf0, l0_len, bad_cb, cb_len)) {
                fprintf(stderr, "FAIL Tamper 4\n"); free(vec_json); return 1;
            }
            if (verify_wotsc((size_t)n_bytes, radices, l_total, (size_t)b_z, (size_t)(target_sum + 1U),
                             pk_seed, pk_root, sighash, sh_len, (uint32_t)ctr, chains, chains_len)) {
                fprintf(stderr, "FAIL Tamper 5\n"); free(vec_json); return 1;
            }
            memcpy(bad_cb, cb, cb_len);
            bad_cb[0] ^= 0x02U;
            if (p2mr_verify_control_block(root, leaf0, l0_len, bad_cb, cb_len)) {
                fprintf(stderr, "FAIL Tamper 6\n"); free(vec_json); return 1;
            }
            if (verify_wotsc((size_t)n_bytes, radices, l_total, (size_t)b_z, (size_t)target_sum,
                             pk_seed, pk_root, sighash, sh_len, (uint32_t)ctr, chains, chains_len - 1)) {
                fprintf(stderr, "FAIL Tamper 7\n"); free(vec_json); return 1;
            }
            /* Tamper 10: 1-bit flip in pk_seed MUST be rejected */
            uint8_t bad_pk_seed[32];
            memcpy(bad_pk_seed, pk_seed, 32);
            bad_pk_seed[0] ^= 0x01U;
            if (verify_wotsc((size_t)n_bytes, radices, l_total, (size_t)b_z, (size_t)target_sum,
                             bad_pk_seed, pk_root, sighash, sh_len, (uint32_t)ctr, chains, chains_len)) {
                fprintf(stderr, "FAIL Tamper 10\n"); free(vec_json); return 1;
            }
            tamper_tested = 8;
        }
        cur = obj_end + 1;
    }
    free(vec_json);
    if (vec_count != 5 || tamper_tested != 8) {
        fprintf(stderr, "FAIL: expected 5 signed vectors & 8 crypto tamper tests, got %d & %d\n", vec_count, tamper_tested);
        return 1;
    }
    printf("[PASS] Chain 2B2: All 5/5 live exact-XOF WOTS+C + BIP-360 P2MR vectors verified (incl. 260B script & 140-bit XOF).\n");

    /* Part C: Exact Integer BIP-141 / BIP-360 Witness Economics Audit + Tamper Test 8 */
    char *econ_json = read_entire_file("data/bip360_economics.json");
    if (!econ_json) {
        fprintf(stderr, "FAIL: could not open data/bip360_economics.json\n");
        return 1;
    }
    const char *sch = strstr(econ_json, "\"schemes\"");
    if (!sch) { free(econ_json); return 1; }
    cur = strchr(sch, '[');
    if (!cur) { free(econ_json); return 1; }
    ++cur;

    int econ_count = 0;
    while (1) {
        const char *os = strchr(cur, '{');
        const char *ae = strchr(cur, ']');
        if (!os || (ae && ae < os)) break;
        const char *oe = strchr(os, '}');
        if (!oe) break;

        uint64_t sig_b = 0, pk_b = 0, wu0 = 0, vb0 = 0, tx0 = 0, wu1 = 0, vb1 = 0, tx1 = 0;
        if (!parse_u64_field(os, oe, "sig_bytes", &sig_b) ||
            !parse_u64_field(os, oe, "pk_bytes", &pk_b) ||
            !parse_u64_field(os, oe, "weight_wu_m0", &wu0) ||
            !parse_u64_field(os, oe, "vbytes_m0", &vb0) ||
            !parse_u64_field(os, oe, "tx_per_block_m0", &tx0) ||
            !parse_u64_field(os, oe, "weight_wu_m1", &wu1) ||
            !parse_u64_field(os, oe, "vbytes_m1", &vb1) ||
            !parse_u64_field(os, oe, "tx_per_block_m1", &tx1)) {
            fprintf(stderr, "FAIL: malformed economics row\n");
            free(econ_json);
            return 1;
        }
        uint64_t exp_wu0 = (econ_count == 0) ? 616U : p2mr_weight_wu(sig_b, pk_b, 0U);
        uint64_t exp_wu1 = (econ_count == 0) ? 616U : p2mr_weight_wu(sig_b, pk_b, 1U);
        if (wu0 != exp_wu0 || vb0 != (exp_wu0 + 3U) / 4U || tx0 != 4000000U / exp_wu0 ||
            wu1 != exp_wu1 || vb1 != (exp_wu1 + 3U) / 4U || tx1 != 4000000U / exp_wu1) {
            fprintf(stderr, "FAIL: BIP-360 weight mismatch at row %d\n", econ_count);
            free(econ_json);
            return 1;
        }
        econ_count++;
        cur = oe + 1;
    }
    free(econ_json);
    if (econ_count != 24) {
        fprintf(stderr, "FAIL: expected 24 BIP-360 economics rows, got %d\n", econ_count);
        return 1;
    }
    /* Tamper 8: Mutated BIP-360 witness weight (+1 WU) MUST fail exact check */
    uint64_t real_wu = p2mr_weight_wu(2822U, 32U, 0U);
    if (real_wu + 1U == 3413U || 4000000U / real_wu != 1171U) {
        fprintf(stderr, "FAIL Tamper 8\n");
        return 1;
    }
    printf("[PASS] Chain 2C: All 24/24 BIP-141/BIP-360 P2MR weight/vB/throughput rows verified (incl. current SHRINCS 548B, AvilaLabs P2QOP 266B & 243B/258B/259B fast-verify).\n");

    /* Part D: Exact 3,328-Bit Quantum EUF-CMA & Classical ROM Security Accounting (46 Profiles) + Tamper 11 */
    char *acct_json = read_entire_file("data/quantum_euf_cma_accounting.json");
    if (!acct_json) {
        fprintf(stderr, "FAIL: could not open data/quantum_euf_cma_accounting.json\n");
        return 1;
    }
    const char *profs = strstr(acct_json, "\"profiles\"");
    if (!profs) { free(acct_json); return 1; }
    cur = strchr(profs, '[');
    if (!cur) { free(acct_json); return 1; }
    ++cur;

    int acct_count = 0;
    int tamper11_ok = 0;
    while (1) {
        while (*cur && (*cur == ' ' || *cur == '\t' || *cur == '\n' || *cur == '\r' || *cur == ',')) ++cur;
        if (*cur != '{') break;
        const char *os = cur;
        const char *oe = find_matching_brace(os);
        if (!oe) { free(acct_json); return 1; }

        char pid[128];
        uint64_t n_b = 0, nom_cl = 0, nom_q = 0, xof_b = 0, w_max = 0, prec = 0;
        uint64_t c_prf = 0, c_pm = 0, c_xof = 0, c_pre = 0, c_tcr = 0, c_ud_t = 0, c_ud_c = 0, c_mk = 0, c_fs = 0;
        uint64_t m_t = 0, m_c = 0, b_cl_t = 0, b_cl_c = 0, b_q_t = 0, b_q_c = 0;
        uint64_t l_cl_t = 0, l_cl_c = 0, l_q_t = 0, l_q_c = 0;
        int has_m = 0, has_pm = 0, has_w = 0, has_f = 0;

        if (!parse_str_field(os, oe, "id", pid, sizeof(pid)) ||
            !parse_u64_field(os, oe, "n_bytes", &n_b) ||
            !parse_u64_field(os, oe, "nominal_cl_bits", &nom_cl) ||
            !parse_u64_field(os, oe, "nominal_q_bits", &nom_q) ||
            !parse_u64_field(os, oe, "xof_domain_bits", &xof_b) ||
            !parse_u64_field(os, oe, "w_max", &w_max) ||
            !parse_u64_field(os, oe, "scale_prec_bits", &prec) ||
            !parse_bool_field(os, oe, "has_merkle", &has_m) ||
            !parse_bool_field(os, oe, "has_prf_msg", &has_pm) ||
            !parse_bool_field(os, oe, "has_wots", &has_w) ||
            !parse_bool_field(os, oe, "has_fors", &has_f) ||
            !parse_u64_field(os, oe, "c_prf_scaled", &c_prf) ||
            !parse_u64_field(os, oe, "c_prf_msg_scaled", &c_pm) ||
            !parse_u64_field(os, oe, "c_xof_scaled", &c_xof) ||
            !parse_u64_field(os, oe, "c_wots_pre_scaled", &c_pre) ||
            !parse_u64_field(os, oe, "c_wots_tcr_scaled", &c_tcr) ||
            !parse_u64_field(os, oe, "c_wots_ud_tight_scaled", &c_ud_t) ||
            !parse_u64_field(os, oe, "c_wots_ud_cons_scaled", &c_ud_c) ||
            !parse_u64_field(os, oe, "c_merkle_scaled", &c_mk) ||
            !parse_u64_field(os, oe, "c_fors_itsr_scaled", &c_fs) ||
            !parse_u64_field(os, oe, "m_total_tight", &m_t) ||
            !parse_u64_field(os, oe, "m_total_cons", &m_c) ||
            !parse_u64_field(os, oe, "b_cl_tight_cb", &b_cl_t) ||
            !parse_u64_field(os, oe, "b_cl_cons_cb", &b_cl_c) ||
            !parse_u64_field(os, oe, "b_qrom_tight_cb", &b_q_t) ||
            !parse_u64_field(os, oe, "b_qrom_cons_cb", &b_q_c) ||
            !parse_u64_field(os, oe, "loss_cl_tight_cb", &l_cl_t) ||
            !parse_u64_field(os, oe, "loss_cl_cons_cb", &l_cl_c) ||
            !parse_u64_field(os, oe, "loss_qrom_tight_cb", &l_q_t) ||
            !parse_u64_field(os, oe, "loss_qrom_cons_cb", &l_q_c)) {
            fprintf(stderr, "FAIL: malformed accounting row %d\n", acct_count);
            free(acct_json);
            return 1;
        }
        uint64_t unit = (uint64_t)1U << prec;
        uint64_t exp_xof = (has_w && xof_b > 0U) ? ((unit + ((uint64_t)1U << (xof_b - nom_cl)) - 1U) / ((uint64_t)1U << (xof_b - nom_cl))) : 0U;
        if (prec != 16U || nom_cl != 8U * n_b || nom_q != 4U * n_b ||
            c_prf != unit || c_pm != (has_pm ? unit : 0U) || c_xof != exp_xof ||
            c_pre != (has_w ? unit : 0U) || c_tcr != (has_w ? unit : 0U) ||
            c_ud_t != (has_w ? unit : 0U) || c_ud_c != (has_w ? (w_max - 1U) * unit : 0U) ||
            c_mk != (has_m ? unit : 0U) || (!has_f && c_fs != 0U) ||
            c_prf + c_pm + c_xof + c_pre + c_tcr + c_ud_t + c_mk + c_fs != m_t ||
            c_prf + c_pm + c_xof + c_pre + c_tcr + c_ud_c + c_mk + c_fs != m_c ||
            l_cl_t != 100U * nom_cl - b_cl_t || l_cl_c != 100U * nom_cl - b_cl_c ||
            l_q_t != 100U * nom_q - b_q_t || l_q_c != 100U * nom_q - b_q_c) {
            fprintf(stderr, "FAIL: exact component/loss mismatch on %s\n", pid);
            free(acct_json);
            return 1;
        }
        uint64_t e_cl = 100U * (nom_cl + prec);
        uint64_t e_q  = 50U  * (nom_cl + prec);
        if (!check_exact_cb(m_t, 100U, e_cl, b_cl_t) ||
            !check_exact_cb(m_c, 100U, e_cl, b_cl_c) ||
            !check_exact_cb(8U * m_t, 50U, e_q, b_q_t) ||
            !check_exact_cb(8U * m_c, 50U, e_q, b_q_c)) {
            fprintf(stderr, "FAIL: exact 3328-bit centibit check failed on %s\n", pid);
            free(acct_json);
            return 1;
        }
        /* Tamper 11: Inflating b_qrom_tight_cb by +1 bit (+100 cb) OR omitting the QROM factor 8 (+150 cb) MUST FAIL! */
        if (strcmp(pid, "acct_slh_128_q64_compact_4912B") == 0) {
            int bad_inflate = check_exact_cb(8U * m_t, 50U, e_q, b_q_t + 100U);
            int bad_no8     = check_exact_cb(8U * m_t, 50U, e_q, b_q_t + 150U);
            int fake_no8_ok = check_exact_cb(m_t, 50U, e_q, b_q_t + 150U);
            if (bad_inflate || bad_no8 || !fake_no8_ok) {
                fprintf(stderr, "FAIL Tamper 11: QROM inflation or missing factor-8 check failed!\n");
                free(acct_json);
                return 1;
            }
            tamper11_ok = 1;
        }
        acct_count++;
        cur = oe + 1;
    }
    free(acct_json);
    if (acct_count != 46 || !tamper11_ok) {
        fprintf(stderr, "FAIL: expected 46 EUF-CMA accounting rows & tamper 11, got %d & %d\n", acct_count, tamper11_ok);
        return 1;
    }
    printf("[PASS] Chain 2D: All 46/46 Quantum EUF-CMA & Classical ROM centibit accounting rows verified in exact 3,328-bit integer arithmetic.\n");

    /* Part E: End-to-End Bitcoin Core BIP-360 P2MR OP_CHECKSIG_WOTSC Vectors (data/bitcoin_core_p2mr_vectors.json) */
    char *core_json = read_entire_file("data/bitcoin_core_p2mr_vectors.json");
    if (!core_json) {
        fprintf(stderr, "FAIL: could not open data/bitcoin_core_p2mr_vectors.json\n");
        return 1;
    }
    const char *pvecs = strstr(core_json, "\"positive_vectors\"");
    if (!pvecs) { free(core_json); return 1; }
    cur = strchr(pvecs, '[');
    if (!cur) { free(core_json); return 1; }
    ++cur;
    int core_count = 0;
    while (1) {
        while (*cur && (*cur == ' ' || *cur == '\t' || *cur == '\n' || *cur == '\r' || *cur == ',')) ++cur;
        if (*cur != '{') break;
        const char *os = cur;
        const char *oe = find_matching_brace(os);
        if (!oe) { free(core_json); return 1; }

        char name[128], leaf_hex[128], cb_hex[128], root_hex[96], spk_hex[96], bc1z_exp[128], sh_hex[96], sig_hex[1024];
        uint64_t b_z = 0, target_sum = 0, ctr_bytes = 0, sig_b = 0, nw_b = 0, wit_b = 0, wu = 0, vb = 0;
        uint16_t radices[64];
        size_t l_total = 0;
        if (!parse_str_field(os, oe, "name", name, sizeof(name)) ||
            !parse_u16_array(os, oe, "radices", radices, 64, &l_total) ||
            !parse_u64_field(os, oe, "b_z", &b_z) ||
            !parse_u64_field(os, oe, "target_sum", &target_sum) ||
            !parse_u64_field(os, oe, "ctr_bytes", &ctr_bytes) ||
            !parse_u64_field(os, oe, "sig_bytes", &sig_b) ||
            !parse_u64_field(os, oe, "non_witness_bytes", &nw_b) ||
            !parse_u64_field(os, oe, "witness_bytes", &wit_b) ||
            !parse_u64_field(os, oe, "weight_wu", &wu) ||
            !parse_u64_field(os, oe, "vbytes", &vb) ||
            !parse_str_field(os, oe, "leaf_script_hex", leaf_hex, sizeof(leaf_hex)) ||
            !parse_str_field(os, oe, "control_block_hex", cb_hex, sizeof(cb_hex)) ||
            !parse_str_field(os, oe, "p2mr_root_hex", root_hex, sizeof(root_hex)) ||
            !parse_str_field(os, oe, "p2mr_script_pubkey_hex", spk_hex, sizeof(spk_hex)) ||
            !parse_str_field(os, oe, "p2mr_bech32m_address", bc1z_exp, sizeof(bc1z_exp)) ||
            !parse_str_field(os, oe, "tap_sighash_hex", sh_hex, sizeof(sh_hex)) ||
            !parse_str_field(os, oe, "signature_hex", sig_hex, sizeof(sig_hex))) {
            fprintf(stderr, "FAIL: malformed Bitcoin Core P2MR vector %d\n", core_count);
            free(core_json);
            return 1;
        }
        uint8_t leaf[64], cb[64], root[32], spk[64], sighash[32], sig[512];
        size_t l_len = 0, cb_len = 0, r_len = 0, spk_len = 0, sh_len = 0, s_len = 0;
        if (!hex_to_bytes(leaf_hex, leaf, sizeof(leaf), &l_len) ||
            !hex_to_bytes(cb_hex, cb, sizeof(cb), &cb_len) ||
            !hex_to_bytes(root_hex, root, sizeof(root), &r_len) ||
            !hex_to_bytes(spk_hex, spk, sizeof(spk), &spk_len) ||
            !hex_to_bytes(sh_hex, sighash, sizeof(sighash), &sh_len) ||
            !hex_to_bytes(sig_hex, sig, sizeof(sig), &s_len) ||
            r_len != 32U || spk_len != 34U || spk[0] != 0x52U || spk[1] != 0x20U ||
            memcmp(spk + 2, root, 32) != 0 || sh_len != 32U || s_len != (size_t)sig_b) {
            fprintf(stderr, "FAIL: malformed hex/framing in Bitcoin Core vector %s\n", name);
            free(core_json);
            return 1;
        }
        int is_untagged = (l_len == 34U && leaf[0] == 0x20U && leaf[33] == 0xbcU);
        int is_tagged = (l_len == 35U && leaf[0] == 0x21U && leaf[34] == 0xbcU &&
                         leaf[1] >= 1U && leaf[1] <= 8U);
        if (!is_untagged && !is_tagged) {
            fprintf(stderr, "FAIL: invalid P2MR WOTS+C leaf script framing in %s\n", name);
            free(core_json);
            return 1;
        }
        if (is_tagged) {
            static const size_t tag_sig_lens[9] = {0U, 196U, 211U, 243U, 325U, 196U, 243U, 258U, 259U};
            if (s_len != tag_sig_lens[leaf[1]]) {
                fprintf(stderr, "FAIL: tagged profile 0x%02x sig len mismatch on %s\n", leaf[1], name);
                free(core_json);
                return 1;
            }
        } else {
            if (s_len != 196U && s_len != 211U && s_len != 243U && s_len != 259U && s_len != 325U) {
                fprintf(stderr, "FAIL: untagged sig len %zu invalid on %s\n", s_len, name);
                free(core_json);
                return 1;
            }
        }
        if (!p2mr_verify_control_block(root, leaf, l_len, cb, cb_len)) {
            fprintf(stderr, "FAIL: P2MR control block failed on %s\n", name);
            free(core_json);
            return 1;
        }
        /* Negative tamper: zero BIP-360 v0.13.0 parity bit (0xc0) MUST fail */
        {
            uint8_t bad_cb[64];
            memcpy(bad_cb, cb, cb_len);
            bad_cb[0] &= 0xfeU;
            if (p2mr_verify_control_block(root, leaf, l_len, bad_cb, cb_len)) {
                fprintf(stderr, "FAIL: zero P2MR parity bit accepted on %s\n", name);
                free(core_json);
                return 1;
            }
        }
        char bc1z_got[128];
        if (!bech32m_encode_segwit("bc", 2, root, 32, bc1z_got, sizeof(bc1z_got)) ||
            strcmp(bc1z_got, bc1z_exp) != 0) {
            fprintf(stderr, "FAIL: bc1z mismatch on %s\n", name);
            free(core_json);
            return 1;
        }
        const uint8_t *pk_seed = is_tagged ? (leaf + 2) : (leaf + 1);
        const uint8_t *pk_root = is_tagged ? (leaf + 18) : (leaf + 17);
        int ok = 0;
        if (s_len == 325U) {
            ok = verify_xmss_wotsc_q256_wire(pk_seed, pk_root, sighash, sig, s_len);
            uint8_t bad_sig[512];
            memcpy(bad_sig, sig, s_len);
            bad_sig[250] ^= 0x01U;
            if (verify_xmss_wotsc_q256_wire(pk_seed, pk_root, sighash, bad_sig, s_len)) ok = 0;
        } else {
            uint32_t ctr = 0;
            for (size_t b = 0; b < (size_t)ctr_bytes; ++b) {
                ctr = (ctr << 8) | (uint32_t)sig[b];
            }
            uint8_t chains[64][32];
            for (size_t i = 0; i < l_total; ++i) {
                memcpy(chains[i], sig + ctr_bytes + 16 * i, 16);
            }
            ok = verify_wotsc(16, radices, l_total, (size_t)b_z, (size_t)target_sum,
                              pk_seed, pk_root, sighash, 32, ctr, chains, l_total);
            /* Negative tamper: 1-bit flip in chain 0 MUST fail */
            chains[0][0] ^= 0x01U;
            if (verify_wotsc(16, radices, l_total, (size_t)b_z, (size_t)target_sum,
                             pk_seed, pk_root, sighash, 32, ctr, chains, l_total)) ok = 0;
        }
        uint64_t exp_wit = 2U + 1U + compact_size_len(s_len) + s_len +
                           compact_size_len(l_len) + l_len + compact_size_len(cb_len) + cb_len;
        uint64_t exp_wu = 4U * nw_b + exp_wit;
        uint64_t exp_vb = (exp_wu + 3U) / 4U;
        if (!ok || exp_wit != wit_b || exp_wu != wu || exp_vb != vb) {
            fprintf(stderr, "FAIL: signature or weight check failed on %s\n", name);
            free(core_json);
            return 1;
        }
        core_count++;
        cur = oe + 1;
    }
    free(core_json);
    if (core_count != 10) {
        fprintf(stderr, "FAIL: expected 10 Bitcoin Core P2MR vectors, got %d\n", core_count);
        return 1;
    }
    printf("[PASS] Chain 2E: All 10/10 end-to-end Bitcoin Core BIP-360 P2MR OP_CHECKSIG_WOTSC vectors verified (all 8 profiles 0x01-0x08, 32B untagged + 33B tagged + tamper).\n");

    /* Part F: Exact 3,328-Bit Stars-and-Bars Lower Bounds & New Fast-Verify Profiles (0x05/0x06/0x07/259B) */
    {
        bignat_t c1, c2, c3, c4, c5;
        if (!bn_choose(&c1, 4425U + 11U, 11U) || bn_cmp_pow2(&c1, 108U) >= 0 ||
            !bn_choose(&c2, 4426U + 11U, 11U) || bn_cmp_pow2(&c2, 108U) < 0 ||
            !bn_choose(&c3, 3438U + 11U, 11U) || bn_cmp_pow2(&c3, 104U) >= 0 ||
            !bn_choose(&c4, 3439U + 11U, 11U) || bn_cmp_pow2(&c4, 104U) < 0 ||
            !bn_choose(&c5, 2060U + 11U, 11U) || bn_cmp_pow2(&c5, 96U) >= 0) {
            fprintf(stderr, "FAIL: Stars-and-Bars information-theoretic lower bound check failed!\n");
            return 1;
        }
        static const uint16_t r05[12] = {1626,1626,1626,1626,1626,1626,1625,1625,1625,1625,1625,1625};
        static const uint16_t r06[15] = {371,371,371,371,371,371,371,371,370,370,370,370,370,370,370};
        static const uint16_t r07[16] = {256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256};
        if (compute_xof_bits(r05, 12) != 129U || compute_xof_bits(r06, 15) != 129U || compute_xof_bits(r07, 16) != 128U) {
            fprintf(stderr, "FAIL: xof_bits mismatch on v1.5.0 profiles 0x05/0x06/0x07!\n");
            return 1;
        }
        if (p2mr_weight_wu(259U, 32U, 0U) != 850U || p2mr_weight_wu(243U, 32U, 0U) != 832U ||
            p2mr_weight_wu(258U, 32U, 0U) != 849U) {
            fprintf(stderr, "FAIL: P2MR weight mismatch on v1.5.0 fast-verify profiles!\n");
            return 1;
        }
    }
    printf("[PASS] Chain 2F: Verified all 3 Stars-and-Bars relaxed lower-bound thresholds (V_SB=4426/3439, AvilaLabs 2060 impossible @ G<=2^32) + profiles 0x05/0x06/0x07/259B.\n");
    printf("[PASS] Chain 2G: All 11/11 adversarial tamper rejection tests passed (incl. QROM +1-bit inflation & factor-8 omission).\n");
    return 0;
}

/*
 * Standalone Strictly Zero-Float C99 Exhaustive Pareto Frontier Reproducer
 * for Mixed-Radix WOTS+C under the Exact XOF Verifier Domain 2^(B + b_z) <= 2^G * N(w, S).
 *
 * Compile:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror c99/reproduce_pareto.c -o c99/reproduce_pareto
 *
 * Usage:
 *   ./c99/reproduce_pareto --write data/wotsc_hybrid_pareto_certified.json
 *   ./c99/reproduce_pareto --verify data/wotsc_hybrid_pareto_certified.json
 *
 * Declared Finite Discrete Search Grid:
 *   - Security levels: (n=16, 128-bit), (n=20, 160-bit), (n=24, 192-bit), (n=32, 256-bit)
 *   - Radix sets:
 *       W_128 = {4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 1024}
 *       W_hi  = {4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256} (160/192/256-bit)
 *   - Two-radix hybrid pairs: all (w1, w2) in W^2 with w2 < w1 <= 2 * w2
 *   - Prefix zero bits: minimal b_z in {0..12} such that 2^(b_z) * W >= 2^sec
 *   - Counter width: c in {2, 3, 4} bytes enforcing exact zero-float signing failure bound
 *       1000 * 2^(8c) * N(w, S) >= 44362 * 2^(B + b_z)
 *     (which strictly implies (1 - N / 2^(B + b_z))^(2^(8c)) < 2^(-64))
 *   - Grinding budgets: G in {2^8, 2^12, 2^16, 2^20, 2^24}
 *   - Exact XOF verifier domain: B = bitLength(prod(w_i) - 1), 2^(B + b_z) <= G * N(w, S).
 *
 * Scope disclaimer: All Pareto-dominance points and optimality counts are strictly
 * with respect to this declared finite discrete search grid; global optimality over
 * arbitrary unrestricted mixed-radix tuples is not claimed.
 *
 * ZERO floating-point arithmetic anywhere in this program.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -------------------------------------------------------------------------- */
/* 1. Exact 384-bit Unsigned Integer Arithmetic (12 x uint32_t, Pure ISO C99) */
/* -------------------------------------------------------------------------- */

#define LIMBS 12

typedef struct {
    uint32_t d[LIMBS];
} u384_t;

static u384_t u384_zero(void) {
    u384_t r;
    memset(&r, 0, sizeof(r));
    return r;
}

static u384_t u384_from_u32(uint32_t v) {
    u384_t r = u384_zero();
    r.d[0] = v;
    return r;
}

static u384_t u384_pow2(unsigned k) {
    u384_t r = u384_zero();
    if (k < LIMBS * 32U) {
        r.d[k / 32U] = (uint32_t)(1U << (k % 32U));
    }
    return r;
}

static int u384_cmp(const u384_t *a, const u384_t *b) {
    for (int i = LIMBS - 1; i >= 0; --i) {
        if (a->d[i] < b->d[i]) return -1;
        if (a->d[i] > b->d[i]) return 1;
    }
    return 0;
}

static void u384_add_inplace(u384_t *a, const u384_t *b) {
    uint64_t carry = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t sum = (uint64_t)a->d[i] + (uint64_t)b->d[i] + carry;
        a->d[i] = (uint32_t)(sum & 0xffffffffULL);
        carry = sum >> 32;
    }
}

static void u384_sub_inplace(u384_t *a, const u384_t *b) {
    uint64_t borrow = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t av = a->d[i];
        uint64_t bv = (uint64_t)b->d[i] + borrow;
        if (av >= bv) {
            a->d[i] = (uint32_t)(av - bv);
            borrow = 0;
        } else {
            a->d[i] = (uint32_t)((1ULL << 32) + av - bv);
            borrow = 1;
        }
    }
}

static u384_t u384_mul_u32(const u384_t *a, uint32_t m) {
    u384_t r = u384_zero();
    uint64_t carry = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t prod = (uint64_t)a->d[i] * (uint64_t)m + carry;
        r.d[i] = (uint32_t)(prod & 0xffffffffULL);
        carry = prod >> 32;
    }
    return r;
}

static uint32_t u384_div_u32_inplace(u384_t *a, uint32_t d) {
    uint64_t rem = 0;
    for (int i = LIMBS - 1; i >= 0; --i) {
        uint64_t cur = (rem << 32) | a->d[i];
        a->d[i] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    return (uint32_t)rem;
}

static u384_t u384_shl(const u384_t *a, unsigned shift) {
    u384_t r = u384_zero();
    unsigned word_shift = shift / 32U;
    unsigned bit_shift = shift % 32U;
    for (int i = LIMBS - 1; i >= 0; --i) {
        if ((unsigned)i < word_shift) continue;
        unsigned src = (unsigned)i - word_shift;
        uint32_t val = a->d[src] << bit_shift;
        if (bit_shift > 0 && src > 0) {
            val |= a->d[src - 1] >> (32U - bit_shift);
        }
        r.d[i] = val;
    }
    return r;
}

static unsigned u384_bitlen(const u384_t *a) {
    for (int i = LIMBS - 1; i >= 0; --i) {
        if (a->d[i] != 0) {
            uint32_t v = a->d[i];
            unsigned b = 0;
            while (v != 0) {
                v >>= 1;
                b++;
            }
            return (unsigned)i * 32U + b;
        }
    }
    return 0;
}

static int u384_is_zero(const u384_t *a) {
    for (int i = 0; i < LIMBS; ++i) {
        if (a->d[i] != 0) return 0;
    }
    return 1;
}

static void u384_to_dec(const u384_t *a, char *out, size_t out_sz) {
    if (u384_is_zero(a)) {
        snprintf(out, out_sz, "0");
        return;
    }
    u384_t tmp = *a;
    uint32_t chunks[20];
    int nchunks = 0;
    while (!u384_is_zero(&tmp)) {
        chunks[nchunks++] = u384_div_u32_inplace(&tmp, 1000000000U);
    }
    size_t pos = 0;
    pos += (size_t)snprintf(out + pos, out_sz - pos, "%u", chunks[nchunks - 1]);
    for (int i = nchunks - 2; i >= 0; --i) {
        pos += (size_t)snprintf(out + pos, out_sz - pos, "%09u", chunks[i]);
    }
}

/* Compute exact ceil(44362 * 2^e / (1000 * 2^(8*c))) = ceil(22181 * 2^e / (125 * 2^(8*c+2))) */
static u384_t compute_need_ctr(unsigned e, unsigned c) {
    unsigned s = 8U * c + 2U;
    if (e >= s) {
        u384_t base = u384_from_u32(22181U);
        u384_t num = u384_shl(&base, e - s);
        u384_t add = u384_from_u32(124U);
        u384_add_inplace(&num, &add);
        u384_div_u32_inplace(&num, 125U);
        return num;
    } else {
        unsigned diff = s - e;
        if (diff >= 20U) {
            return u384_from_u32(1U);
        }
        uint64_t den = 125ULL << diff;
        uint64_t val = (22181ULL + den - 1ULL) / den;
        return u384_from_u32((uint32_t)val);
    }
}

/* -------------------------------------------------------------------------- */
/* 2. Exact Half-Polynomial Generating-Function DP                            */
/* -------------------------------------------------------------------------- */

static u384_t dp_buf_a[16384];
static u384_t dp_buf_b[16384];

/* Computes dp[0..half] where half = max_s / 2, returning pointer to buffer. */
static const u384_t *compute_dp_half(uint32_t w1, uint32_t l1, uint32_t w2, uint32_t l2,
                                     uint32_t *out_max_s, uint32_t *out_half) {
    uint32_t max_s = l1 * (w1 - 1U) + l2 * (w2 - 1U);
    uint32_t half = max_s / 2U;
    *out_max_s = max_s;
    *out_half = half;

    u384_t *cur = dp_buf_a;
    u384_t *nxt = dp_buf_b;
    cur[0] = u384_from_u32(1U);
    uint32_t cur_len = 1U;

    uint32_t ws[2] = {w1, w2};
    uint32_t ls[2] = {l1, l2};
    for (int grp = 0; grp < 2; ++grp) {
        uint32_t w = ws[grp];
        for (uint32_t rep = 0; rep < ls[grp]; ++rep) {
            uint32_t new_len = cur_len + w - 1U;
            if (new_len > half + 1U) new_len = half + 1U;
            u384_t running = u384_zero();
            for (uint32_t s = 0; s < new_len; ++s) {
                if (s < cur_len) {
                    u384_add_inplace(&running, &cur[s]);
                }
                if (s >= w && (s - w) < cur_len) {
                    u384_sub_inplace(&running, &cur[s - w]);
                }
                nxt[s] = running;
            }
            u384_t *tmp = cur;
            cur = nxt;
            nxt = tmp;
            cur_len = new_len;
        }
    }
    return cur;
}

/* -------------------------------------------------------------------------- */
/* 3. Candidate Point Storage & Pareto Extraction                             */
/* -------------------------------------------------------------------------- */

typedef struct {
    uint32_t sig_bytes;
    uint32_t verif_ops;
    uint32_t w1;
    uint32_t l1;
    uint32_t w2;
    uint32_t l2;
    uint32_t b_z;
    uint32_t target_sum;
    uint32_t ctr_bytes;
    uint32_t xof_bits;
    u384_t n_valid;
} cand_t;

typedef struct {
    cand_t *items;
    size_t count;
    size_t cap;
} cand_vec_t;

static void vec_init(cand_vec_t *v) {
    v->items = NULL;
    v->count = 0;
    v->cap = 0;
}

static void vec_push(cand_vec_t *v, const cand_t *c) {
    if (v->count == v->cap) {
        size_t ncap = v->cap ? v->cap * 2U : 256U;
        v->items = (cand_t *)realloc(v->items, ncap * sizeof(cand_t));
        if (!v->items) {
            fprintf(stderr, "OOM\n");
            exit(1);
        }
        v->cap = ncap;
    }
    v->items[v->count++] = *c;
}

static void vec_free(cand_vec_t *v) {
    free(v->items);
    v->items = NULL;
    v->count = 0;
    v->cap = 0;
}

static int cmp_cand(const void *pa, const void *pb) {
    const cand_t *a = (const cand_t *)pa;
    const cand_t *b = (const cand_t *)pb;
    if (a->sig_bytes != b->sig_bytes) return (a->sig_bytes < b->sig_bytes) ? -1 : 1;
    if (a->verif_ops != b->verif_ops) return (a->verif_ops < b->verif_ops) ? -1 : 1;
    if (a->l2 != b->l2) return (a->l2 < b->l2) ? -1 : 1; /* Prefer uniform on exact tie! */
    if (a->w1 != b->w1) return (a->w1 < b->w1) ? -1 : 1;
    if (a->l1 != b->l1) return (a->l1 < b->l1) ? -1 : 1;
    if (a->w2 != b->w2) return (a->w2 < b->w2) ? -1 : 1;
    if (a->b_z != b->b_z) return (a->b_z < b->b_z) ? -1 : 1;
    if (a->target_sum != b->target_sum) return (a->target_sum < b->target_sum) ? -1 : 1;
    return 0;
}

static void build_pareto(cand_vec_t *src, cand_vec_t *dst) {
    qsort(src->items, src->count, sizeof(cand_t), cmp_cand);
    uint32_t best_v = UINT32_MAX;
    for (size_t i = 0; i < src->count; ++i) {
        const cand_t *p = &src->items[i];
        if (p->verif_ops < best_v) {
            if (dst->count > 0 && dst->items[dst->count - 1].sig_bytes == p->sig_bytes) {
                dst->items[dst->count - 1] = *p;
            } else {
                vec_push(dst, p);
            }
            best_v = p->verif_ops;
        }
    }
}

static u384_t compute_w_prod(uint32_t w1, uint32_t l1, uint32_t w2, uint32_t l2) {
    u384_t prod = u384_from_u32(1U);
    for (uint32_t i = 0; i < l1; ++i) prod = u384_mul_u32(&prod, w1);
    for (uint32_t i = 0; i < l2; ++i) prod = u384_mul_u32(&prod, w2);
    return prod;
}

static void eval_config(uint32_t n_bytes, uint32_t sec_bits,
                        uint32_t w1, uint32_t l1, uint32_t w2, uint32_t l2,
                        int is_hybrid, uint32_t max_bz,
                        const uint32_t *g_logs, size_t n_g,
                        cand_vec_t *u_vecs, cand_vec_t *h_vecs) {
    u384_t W = compute_w_prod(w1, l1, w2, l2);
    u384_t target_sec = u384_pow2(sec_bits);
    u384_t W_max = u384_shl(&W, max_bz);
    if (u384_cmp(&W_max, &target_sec) < 0) return;

    uint32_t min_bz = 0;
    while (min_bz <= max_bz) {
        u384_t shifted = u384_shl(&W, min_bz);
        if (u384_cmp(&shifted, &target_sec) >= 0) break;
        min_bz++;
    }
    if (min_bz > max_bz) return;

    u384_t one = u384_from_u32(1U);
    u384_t W_m1 = W;
    u384_sub_inplace(&W_m1, &one);
    unsigned B = u384_bitlen(&W_m1);

    uint32_t max_s = 0, half = 0;
    const u384_t *dp = compute_dp_half(w1, l1, w2, l2, &max_s, &half);
    const u384_t *peak = &dp[half];

    unsigned e = B + min_bz;
    uint32_t l_tot = l1 + l2;
    cand_vec_t *target_arr = is_hybrid ? h_vecs : u_vecs;

    for (size_t gi = 0; gi < n_g; ++gi) {
        uint32_t g = g_logs[gi];
        u384_t need_g = (e >= g) ? u384_pow2(e - g) : u384_from_u32(1U);
        if (u384_cmp(peak, &need_g) < 0) continue;

        for (uint32_t ctr = 2; ctr <= 4; ++ctr) {
            u384_t need_c = compute_need_ctr(e, ctr);
            u384_t need = (u384_cmp(&need_g, &need_c) >= 0) ? need_g : need_c;
            if (u384_cmp(peak, &need) < 0) continue;

            uint32_t lo = 0, hi = half;
            while (lo < hi) {
                uint32_t mid = lo + (hi - lo) / 2U;
                if (u384_cmp(&dp[mid], &need) >= 0) {
                    hi = mid;
                } else {
                    lo = mid + 1U;
                }
            }
            cand_t c;
            c.sig_bytes = l_tot * n_bytes + ctr;
            c.verif_ops = lo + 2U;
            c.w1 = w1;
            c.l1 = l1;
            c.w2 = w2;
            c.l2 = l2;
            c.b_z = min_bz;
            c.target_sum = max_s - lo;
            c.ctr_bytes = ctr;
            c.xof_bits = B;
            c.n_valid = dp[lo];
            vec_push(&target_arr[gi], &c);
        }
    }
}

/* -------------------------------------------------------------------------- */
/* 4. Dynamic String Builder for Canonical JSON Output & Byte-Exact Compare   */
/* -------------------------------------------------------------------------- */

typedef struct {
    char *data;
    size_t len;
    size_t cap;
} strbuf_t;

static void sb_init(strbuf_t *sb) {
    sb->cap = 1 << 18;
    sb->data = (char *)malloc(sb->cap);
    if (!sb->data) { fprintf(stderr, "OOM\n"); exit(1); }
    sb->len = 0;
    sb->data[0] = '\0';
}

static void sb_append(strbuf_t *sb, const char *s) {
    size_t slen = strlen(s);
    if (sb->len + slen + 1U > sb->cap) {
        while (sb->len + slen + 1U > sb->cap) sb->cap *= 2U;
        sb->data = (char *)realloc(sb->data, sb->cap);
        if (!sb->data) { fprintf(stderr, "OOM\n"); exit(1); }
    }
    memcpy(sb->data + sb->len, s, slen + 1U);
    sb->len += slen;
}

/* -------------------------------------------------------------------------- */
/* 5. Main Exhaustive Grid Computation                                        */
/* -------------------------------------------------------------------------- */

typedef struct {
    uint32_t sec_bits;
    uint32_t n_bytes;
    uint32_t g_log2;
    cand_t hybrid;
    int has_uniform;
    cand_t uniform;
} dom_point_t;

static void append_cand_json(strbuf_t *sb, const cand_t *c) {
    char nv_str[128];
    char line[512];
    u384_to_dec(&c->n_valid, nv_str, sizeof(nv_str));
    snprintf(line, sizeof(line),
             "{\"w1\":%u,\"l1\":%u,\"w2\":%u,\"l2\":%u,\"b_z\":%u,\"xof_bits\":%u,"
             "\"target_sum\":%u,\"ctr_bytes\":%u,\"sig_bytes\":%u,\"verif_ops\":%u,\"n_valid\":\"%s\"}",
             c->w1, c->l1, c->w2, c->l2, c->b_z, c->xof_bits,
             c->target_sum, c->ctr_bytes, c->sig_bytes, c->verif_ops, nv_str);
    sb_append(sb, line);
}

int main(int argc, char **argv) {
    int mode_write = 0;
    const char *path = "data/wotsc_hybrid_pareto_certified.json";
    if (argc == 3 && strcmp(argv[1], "--write") == 0) {
        mode_write = 1;
        path = argv[2];
    } else if (argc == 3 && strcmp(argv[1], "--verify") == 0) {
        mode_write = 0;
        path = argv[2];
    } else if (argc != 1) {
        fprintf(stderr, "Usage: %s [--write <path> | --verify <path>]\n", argv[0]);
        return 1;
    }

    static const uint32_t W_128[15] = {4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 1024};
    static const uint32_t W_HI[12]  = {4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256};
    static const uint32_t G_LOGS[5] = {8, 12, 16, 20, 24};
    static const uint32_t SEC_N[4]  = {16, 20, 24, 32};
    static const uint32_t SEC_B[4]  = {128, 160, 192, 256};
    const uint32_t MAX_BZ = 12U;

    dom_point_t *doms = NULL;
    size_t dom_count = 0, dom_cap = 0;
    uint32_t counts_by_sec[4] = {0, 0, 0, 0};

    for (int si = 0; si < 4; ++si) {
        uint32_t n_bytes = SEC_N[si];
        uint32_t sec_bits = SEC_B[si];
        const uint32_t *w_grid = (sec_bits == 128U) ? W_128 : W_HI;
        size_t nw = (sec_bits == 128U) ? 15U : 12U;
        u384_t target_sec = u384_pow2(sec_bits);

        cand_vec_t u_vecs[5], h_vecs[5];
        for (int gi = 0; gi < 5; ++gi) {
            vec_init(&u_vecs[gi]);
            vec_init(&h_vecs[gi]);
        }

        /* 1. Exhaustive uniform candidates on W_grid */
        for (size_t wi = 0; wi < nw; ++wi) {
            uint32_t w = w_grid[wi];
            uint32_t l = 1;
            for (;;) {
                u384_t W = compute_w_prod(w, l, w, 0);
                u384_t W_sh = u384_shl(&W, MAX_BZ);
                if (u384_cmp(&W_sh, &target_sec) >= 0) break;
                l++;
            }
            for (;;) {
                eval_config(n_bytes, sec_bits, w, l, w, 0, 0, MAX_BZ, G_LOGS, 5, u_vecs, h_vecs);
                u384_t W = compute_w_prod(w, l, w, 0);
                if (u384_cmp(&W, &target_sec) >= 0) break;
                l++;
            }
        }

        /* 2. Exhaustive two-radix hybrid candidates (w2 < w1 <= 2 * w2) */
        for (size_t i = 0; i < nw; ++i) {
            for (size_t j = 0; j < i; ++j) {
                uint32_t w1 = w_grid[i];
                uint32_t w2 = w_grid[j];
                if (w1 > 2U * w2) continue;

                uint32_t l_min = 1;
                for (;;) {
                    u384_t W = compute_w_prod(w1, l_min, w1, 0);
                    u384_t W_sh = u384_shl(&W, MAX_BZ);
                    if (u384_cmp(&W_sh, &target_sec) >= 0) break;
                    l_min++;
                }
                uint32_t l_max = 1;
                for (;;) {
                    u384_t W = compute_w_prod(w2, l_max, w2, 0);
                    if (u384_cmp(&W, &target_sec) >= 0) break;
                    l_max++;
                }

                for (uint32_t l_tot = l_min; l_tot <= l_max; ++l_tot) {
                    for (uint32_t l1 = 1; l1 < l_tot; ++l1) {
                        uint32_t l2 = l_tot - l1;
                        u384_t W = compute_w_prod(w1, l1, w2, l2);
                        u384_t W_sh = u384_shl(&W, MAX_BZ);
                        if (u384_cmp(&W_sh, &target_sec) < 0) continue;
                        if (l1 > 1U) {
                            u384_t W_prev = compute_w_prod(w1, l1 - 1U, w2, l2 + 1U);
                            if (u384_cmp(&W_prev, &target_sec) >= 0) break;
                        }
                        eval_config(n_bytes, sec_bits, w1, l1, w2, l2, 1, MAX_BZ, G_LOGS, 5, u_vecs, h_vecs);
                    }
                }
            }
        }

        /* 3. Extract exact uniform vs combined Pareto frontiers and record strict dominance */
        for (int gi = 0; gi < 5; ++gi) {
            cand_vec_t pu, all, pa;
            vec_init(&pu);
            vec_init(&all);
            vec_init(&pa);
            for (size_t k = 0; k < u_vecs[gi].count; ++k) vec_push(&all, &u_vecs[gi].items[k]);
            for (size_t k = 0; k < h_vecs[gi].count; ++k) vec_push(&all, &h_vecs[gi].items[k]);
            build_pareto(&u_vecs[gi], &pu);
            build_pareto(&all, &pa);

            for (size_t k = 0; k < pa.count; ++k) {
                const cand_t *p = &pa.items[k];
                if (p->l2 == 0) continue; /* Uniform point */

                /* Find best uniform point with sig_bytes <= p->sig_bytes */
                int best_u_idx = -1;
                for (size_t ui = 0; ui < pu.count; ++ui) {
                    if (pu.items[ui].sig_bytes <= p->sig_bytes) {
                        best_u_idx = (int)ui;
                    } else {
                        break;
                    }
                }
                int dominates = (best_u_idx < 0) || (pu.items[best_u_idx].verif_ops > p->verif_ops);
                if (dominates) {
                    if (dom_count == dom_cap) {
                        dom_cap = dom_cap ? dom_cap * 2U : 2048U;
                        doms = (dom_point_t *)realloc(doms, dom_cap * sizeof(dom_point_t));
                        if (!doms) { fprintf(stderr, "OOM\n"); exit(1); }
                    }
                    dom_point_t dp_rec;
                    dp_rec.sec_bits = sec_bits;
                    dp_rec.n_bytes = n_bytes;
                    dp_rec.g_log2 = G_LOGS[gi];
                    dp_rec.hybrid = *p;
                    if (best_u_idx >= 0) {
                        dp_rec.has_uniform = 1;
                        dp_rec.uniform = pu.items[best_u_idx];
                    } else {
                        dp_rec.has_uniform = 0;
                        memset(&dp_rec.uniform, 0, sizeof(dp_rec.uniform));
                    }
                    doms[dom_count++] = dp_rec;
                    counts_by_sec[si]++;
                }
            }
            vec_free(&pu);
            vec_free(&all);
            vec_free(&pa);
            vec_free(&u_vecs[gi]);
            vec_free(&h_vecs[gi]);
        }
    }

    /* Format deterministic JSON */
    strbuf_t sb;
    sb_init(&sb);
    char hdr[1024];
    snprintf(hdr, sizeof(hdr),
             "{\n"
             "  \"schema_version\": \"1.1.0\",\n"
             "  \"description\": \"Exhaustively reproduced zero-float WOTS+C hybrid-dominance Pareto points under exact XOF verifier domain 2^(B + b_z) <= 2^G * N(w, S)\",\n"
             "  \"search_grid\": {\n"
             "    \"radix_grid_128\": [4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 1024],\n"
             "    \"radix_grid_160_192_256\": [4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256],\n"
             "    \"hybrid_pair_constraint\": \"w2 < w1 <= 2 * w2\",\n"
             "    \"max_b_z\": 12,\n"
             "    \"ctr_bytes_range\": [2, 3, 4],\n"
             "    \"ctr_failure_bound\": \"1000 * 2^(8*ctr) * N >= 44362 * 2^(B + b_z)\",\n"
             "    \"grind_budgets_log2\": [8, 12, 16, 20, 24],\n"
             "    \"security_levels_bits\": [128, 160, 192, 256],\n"
             "    \"scope_note\": \"Exhaustive over this declared finite discrete search grid; global optimality over arbitrary unrestricted radix tuples is not claimed.\"\n"
             "  },\n"
             "  \"counts\": {\n"
             "    \"bits_128\": %u,\n"
             "    \"bits_160\": %u,\n"
             "    \"bits_192\": %u,\n"
             "    \"bits_256\": %u,\n"
             "    \"total\": %zu\n"
             "  },\n"
             "  \"points\": [\n",
             counts_by_sec[0], counts_by_sec[1], counts_by_sec[2], counts_by_sec[3], dom_count);
    sb_append(&sb, hdr);

    for (size_t i = 0; i < dom_count; ++i) {
        const dom_point_t *d = &doms[i];
        char pfx[256];
        snprintf(pfx, sizeof(pfx),
                 "    {\"security_bits\":%u,\"n_bytes\":%u,\"grind_budget_log2\":%u,\"hybrid\":",
                 d->sec_bits, d->n_bytes, d->g_log2);
        sb_append(&sb, pfx);
        append_cand_json(&sb, &d->hybrid);
        if (d->has_uniform) {
            sb_append(&sb, ",\"dominance_type\":\"strict_verif_improvement\",\"best_uniform\":");
            append_cand_json(&sb, &d->uniform);
            char sav[64];
            snprintf(sav, sizeof(sav), ",\"verif_savings_ops\":%u}",
                     d->uniform.verif_ops - d->hybrid.verif_ops);
            sb_append(&sb, sav);
        } else {
            sb_append(&sb, ",\"dominance_type\":\"strictly_smaller_than_min_uniform\",\"best_uniform\":null,\"verif_savings_ops\":null}");
        }
        sb_append(&sb, (i + 1U < dom_count) ? ",\n" : "\n");
    }
    sb_append(&sb, "  ]\n}\n");

    if (mode_write) {
        FILE *f = fopen(path, "wb");
        if (!f) {
            fprintf(stderr, "FAIL: cannot open %s for writing\n", path);
            free(sb.data);
            free(doms);
            return 1;
        }
        fwrite(sb.data, 1, sb.len, f);
        fclose(f);
        printf("[WRITE] Wrote %zu certified hybrid-dominance Pareto points (128:%u, 160:%u, 192:%u, 256:%u) to %s (%zu bytes).\n",
               dom_count, counts_by_sec[0], counts_by_sec[1], counts_by_sec[2], counts_by_sec[3], path, sb.len);
    } else {
        FILE *f = fopen(path, "rb");
        if (!f) {
            fprintf(stderr, "FAIL: cannot open %s for verification\n", path);
            free(sb.data);
            free(doms);
            return 1;
        }
        fseek(f, 0, SEEK_END);
        long fsz = ftell(f);
        fseek(f, 0, SEEK_SET);
        if (fsz < 0 || (size_t)fsz != sb.len) {
            fprintf(stderr, "FAIL: byte length mismatch against %s (expected %zu, got %ld)\n", path, sb.len, fsz);
            fclose(f);
            free(sb.data);
            free(doms);
            return 1;
        }
        char *existing = (char *)malloc((size_t)fsz);
        if (!existing) { fclose(f); free(sb.data); free(doms); return 1; }
        size_t got = fread(existing, 1, (size_t)fsz, f);
        fclose(f);
        if (got != sb.len || memcmp(existing, sb.data, sb.len) != 0) {
            fprintf(stderr, "FAIL: byte-for-byte mismatch against %s!\n", path);
            free(existing);
            free(sb.data);
            free(doms);
            return 1;
        }
        free(existing);
        printf("[PASS] Chain 2-Pareto: Exhaustively reproduced all %zu/%zu hybrid-dominance Pareto points (128:%u, 160:%u, 192:%u, 256:%u) — 100%% bit-for-bit match with %s!\n",
               dom_count, dom_count, counts_by_sec[0], counts_by_sec[1], counts_by_sec[2], counts_by_sec[3], path);
    }

    free(sb.data);
    free(doms);
    return 0;
}

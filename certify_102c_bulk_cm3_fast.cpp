// Adapted from Chucheng Xiang, dodecahedron-packing-bounds v1.0.0,
// proof_s28_s5/certify_dod_s28_s5_tm3.cpp
// https://github.com/xccElephant/dodecahedron-packing-bounds/tree/8ee13e80c7379ed272e8237c00f8a4f1a500e9bd
// Copyright (c) 2026 Chucheng Xiang. MIT license, see LICENSE.
// Modifications copyright (c) 2026 Anders Houlberg.
/*
 * Zero-Gap, Zero-FMA Hardware FE_UPWARD Higham-gamma_n Single-Pass
 * Pure-Polynomial 5D-Angular Factored TM3 + Full-CM3 Bulk & Tail Certifier for
 * Tao Constant 102c v2 (Regular Dodecahedra in R^3, I_h, S0+S1+S5+S6+S10+S12,
 * Syzygy-60, max_kt=13 / radial degree 26, cert_102c_m12_60grp_sealed_v4_bulk02.h).
 *
 * Certifies BOTH:
 *   1. Finite slabs [r_lo, r_hi] x C_{Ih} x V_I  (exact 7,200x fundamental domain,
 *      with midpoint-screened symmetric TM1 overlap witness verified in hardware FE_UPWARD
 *      using outward-rounded M6_IV; note that std::exp in find_dod_midpoint_witness / Pass 2
 *      is strictly an untrusted candidate-proposal heuristic whose output is rigorously
 *      verified by test_y_tm1 — never affecting soundness).
 *   2. Compact infinite outer tail r in [R_inf, +inf) via exact reciprocal substitution
 *      tau = 1/r in [0, div_up(1, R_inf)], proving r^{-2*MAX_KT} P(r u_hat, R) < 0 on ALL tau in [0, tau_hi].
 *
 * HIGHAM-GAMMA_N DIRECTED-ROUNDING DERIVATION (IEEE-754 binary64, FE_UPWARD, ZERO FMA):
 *   Under FE_UPWARD with zero FMA, every elementary op fl(a op b) satisfies
 *   |fl(a op b) - (a op b)| <= u_dir * |a op b| + eta, where u_dir = 2^-52 = 2.22045e-16
 *   and eta = 2^-1074 = 4.94e-324. For a bilinear/dot sum of length n, Higham's Lemma 3.1
 *   gives |fl(sum) - sum| <= gamma_n^dir * sum |a_i b_i| + n*eta, with
 *   gamma_n^dir = n*u_dir / (1 - n*u_dir):
 *     - add2/add3/add5 / scale_exact (n <= 2):        gamma_2^dir   = 4.44e-16 << 1.0e-14 (22x slack)
 *     - TM3_5D add/scale/acc (n <= 4):                gamma_4^dir   = 8.88e-16 << 2.0e-14 (22x slack)
 *     - mul2 (n <= 20), mul3 (n <= 40),
 *       mul_2d_5d / mul_3d_5d (n <= 120):             gamma_120^dir = 2.67e-14 << 2.0e-13 (7.5x slack)
 *     - mul5 / sqr5 / mul5_6d / TM3_6D::acc (n<=225): gamma_225^dir = 5.00e-14 << 3.0e-13 (6.0x slack)
 *   Plus additive underflow cushions (1e-290 / 1e-280 >> n*eta ~ 1e-320).
 *
 * Compile (STRICTLY ZERO FMA, STRICT ROUNDING, MANDATORY SHA-256 PROVENANCE):
 *   ARM64/Clang: clang++ -O2 -std=c++17 -frounding-math -ffp-contract=off -pthread \
 *     -DCERT_HEADER=\"cert_102c_m12_60grp_sealed_v4_bulk02.h\" \
 *     -DCERT_HDR_SHA256=\"<64-hex>\" -DCERT_SRC_SHA256=\"<64-hex>\" \
 *     certify_102c_bulk_cm3_fast.cpp -o ./certify_102c_v2_bulk
 *   x86-64/GCC:  g++ -O2 -std=c++17 -frounding-math -ffp-contract=off -mno-fma -pthread ...
 */
#if !defined(__GNUC__) || defined(__clang__)
#pragma STDC FENV_ACCESS ON
#endif

#include <atomic>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <string>
#include <vector>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <chrono>

#if defined(__APPLE__)
#include <mach-o/dyld.h>
#include <climits>
#elif defined(__linux__)
#include <unistd.h>
#include <climits>
#endif

#ifndef CERT_HEADER
#error "CERT_HEADER must be defined via -DCERT_HEADER=\"...\" at compile time."
#endif
#ifndef CERT_SRC_SHA256
#error "CERT_SRC_SHA256 must be defined via -DCERT_SRC_SHA256=\"<64-hex>\" at compile time."
#endif
#ifndef CERT_HDR_SHA256
#error "CERT_HDR_SHA256 must be defined via -DCERT_HDR_SHA256=\"<64-hex>\" at compile time."
#endif
#include CERT_HEADER

// ===========================================================================
// 0. Zero-Dependency FIPS-180-4 SHA-256 for Runtime Executable Provenance
// ===========================================================================
static std::string compute_file_sha256(const char* path) {
    static const uint32_t K[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    auto rotr = [](uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); };
    uint32_t H[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    auto compress = [&](const uint8_t blk[64]) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i)
            w[i] = ((uint32_t)blk[4*i] << 24) | ((uint32_t)blk[4*i+1] << 16) | ((uint32_t)blk[4*i+2] << 8) | blk[4*i+3];
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=H[0],b=H[1],c=H[2],d=H[3],e=H[4],f=H[5],g=H[6],h=H[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        H[0]+=a; H[1]+=b; H[2]+=c; H[3]+=d; H[4]+=e; H[5]+=f; H[6]+=g; H[7]+=h;
    };
    std::FILE* fp = std::fopen(path, "rb");
    if (!fp) return "UNAVAILABLE";
    uint8_t buf[65536], tail[64];
    size_t tail_len = 0;
    uint64_t total_bytes = 0;
    size_t nread = 0;
    while ((nread = std::fread(buf, 1, sizeof(buf), fp)) > 0) {
        total_bytes += nread;
        size_t pos = 0;
        if (tail_len > 0) {
            size_t need = 64 - tail_len;
            size_t take = (nread < need) ? nread : need;
            std::memcpy(tail + tail_len, buf, take);
            tail_len += take; pos += take;
            if (tail_len == 64) { compress(tail); tail_len = 0; }
        }
        while (pos + 64 <= nread) { compress(buf + pos); pos += 64; }
        if (pos < nread) { tail_len = nread - pos; std::memcpy(tail, buf + pos, tail_len); }
    }
    std::fclose(fp);
    tail[tail_len++] = 0x80u;
    if (tail_len > 56) {
        std::memset(tail + tail_len, 0, 64 - tail_len);
        compress(tail);
        tail_len = 0;
    }
    std::memset(tail + tail_len, 0, 56 - tail_len);
    uint64_t bits = total_bytes * 8ULL;
    for (int i = 0; i < 8; ++i) tail[56 + i] = (uint8_t)((bits >> (56 - 8*i)) & 0xffu);
    compress(tail);
    char hex[65];
    for (int i = 0; i < 8; ++i) std::snprintf(hex + 8*i, 9, "%08x", H[i]);
    hex[64] = '\0';
    return std::string(hex);
}

static std::string compute_self_sha256(const char* argv0) {
#if defined(__APPLE__)
    uint32_t sz = 0;
    _NSGetExecutablePath(nullptr, &sz);
    std::vector<char> pbuf(sz + 1, 0);
    if (_NSGetExecutablePath(pbuf.data(), &sz) == 0) {
        char resolved[PATH_MAX];
        const char* p = realpath(pbuf.data(), resolved) ? resolved : pbuf.data();
        return compute_file_sha256(p);
    }
#elif defined(__linux__)
    char pbuf[PATH_MAX];
    ssize_t len = readlink("/proc/self/exe", pbuf, sizeof(pbuf) - 1);
    if (len > 0) {
        pbuf[len] = '\0';
        return compute_file_sha256(pbuf);
    }
#endif
    return compute_file_sha256(argv0);
}

static bool is_hex64(const char* s) {
    if (!s || std::strlen(s) != 64) return false;
    for (int i = 0; i < 64; ++i) {
        char c = s[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
    }
    return true;
}

// ===========================================================================
// 1. Hardware FE_UPWARD Primitives & Interval Arithmetic
// ===========================================================================
static inline double add_up(double a, double b) { return a + b; }
static inline double add_dn(double a, double b) { return -((-a) + (-b)); }
static inline double sub_up(double a, double b) { return a - b; }
static inline double sub_dn(double a, double b) { return -(b - a); }
static inline double mul_up(double a, double b) { return a * b; }
static inline double mul_dn(double a, double b) { return -((-a) * b); }
static inline double div_up(double a, double b) { return a / b; }
static inline double div_dn(double a, double b) { return -((-a) / b); }
static inline double sqrt_up(double a) { return (a <= 0.0) ? 0.0 : std::sqrt(a); }
static inline double sqrt_dn(double a) {
    if (a <= 0.0) return 0.0;
    double r = std::sqrt(a);
    r = std::nextafter(r, -1e300); r = std::nextafter(r, -1e300);
    return r < 0.0 ? 0.0 : r;
}

#include <limits>
#include <cfloat>
#ifdef __FAST_MATH__
#error "Fast math invalidates directed interval arithmetic."
#endif
static_assert(FLT_EVAL_METHOD == 0 && std::numeric_limits<double>::is_iec559
  && std::numeric_limits<double>::digits == 53 && std::numeric_limits<double>::max_exponent == 1024,
  "binary64 with no excess precision required");
static void fail_tm(const char *msg) {
    std::fprintf(stderr, "TM audit failed: %s\n", msg);
    std::abort();
}
static void start_tm() {
    if (std::fesetround(FE_UPWARD) || std::fegetround()!=FE_UPWARD) fail_tm("rounding mode");
    volatile double one = 1., three = 3., two = 2., small = 0x1p-54, tiny = 0x1p-1074, half = .5;
    if (add_up(one,small)!=0x1.0000000000001p0 || add_dn(one,small)!=1. ||
        sub_up(one,-small)!=0x1.0000000000001p0 || sub_dn(one,-small)!=1. ||
        mul_up(tiny,half)!=0x1p-1074 || mul_dn(tiny,half)!=0. ||
        !(div_dn(one,three) < div_up(one,three)) ||
        !(sqrt_dn(two) < sqrt_up(two)))
        fail_tm("rounding or gradual underflow");
    if (std::feclearexcept(FE_ALL_EXCEPT)) fail_tm("clear exceptions");
}
static void finish_tm() {
    if (std::fegetround()!=FE_UPWARD ||
        std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))
        fail_tm("arithmetic exception or rounding mode change");
}

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    Iv(double v) : lo(v), hi(v) {}
    Iv(double l, double h) : lo(l), hi(h) {}
    Iv(CertIv c) : lo(c.lo), hi(c.hi) {}
};
static inline Iv iv_add(Iv a, Iv b) { return Iv(add_dn(a.lo, b.lo), add_up(a.hi, b.hi)); }
static inline Iv iv_sub(Iv a, Iv b) { return Iv(sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)); }
static inline Iv iv_neg(Iv a) { return Iv(-a.hi, -a.lo); }
static inline Iv iv_mul(Iv a, Iv b) {
    double p1=mul_dn(a.lo,b.lo), p2=mul_dn(a.lo,b.hi), p3=mul_dn(a.hi,b.lo), p4=mul_dn(a.hi,b.hi);
    double q1=mul_up(a.lo,b.lo), q2=mul_up(a.lo,b.hi), q3=mul_up(a.hi,b.lo), q4=mul_up(a.hi,b.hi);
    return Iv(std::min(std::min(p1,p2),std::min(p3,p4)), std::max(std::max(q1,q2),std::max(q3,q4)));
}
static inline Iv iv_sqr(Iv a) {
    if (a.lo >= 0.0) return Iv(mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi));
    if (a.hi <= 0.0) return Iv(mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo));
    double m = std::max(-a.lo, a.hi);
    return Iv(0.0, mul_up(m, m));
}
static inline Iv iv_div_pos(Iv a, Iv b) {
    double lo = (a.lo >= 0.0) ? div_dn(a.lo, b.hi) : div_dn(a.lo, b.lo);
    double hi = (a.hi >= 0.0) ? div_up(a.hi, b.lo) : div_up(a.hi, b.hi);
    return Iv(lo, hi);
}
static inline Iv iv_sqrt(Iv a) { return Iv(sqrt_dn(a.lo), sqrt_up(a.hi)); }

static bool g_use_recenter = true;
static int g_num_threads = 12;

static inline int pick_recenter_slab(double xm) {
    if (!g_use_recenter || N_RECENTER_SLABS <= 0) return -1;
    int best = -1;
    double best_dist = 1e300;
    for (int s = 0; s < N_RECENTER_SLABS; ++s) {
        double d = std::fabs(xm - RECENTER_SLABS[s].r0);
        if (d < best_dist) { best_dist = d; best = s; }
    }
    return best;
}

static inline void fold_coeff(double lo, double hi, double& out, double& rerr) {
    double mid = 0.5 * (lo + hi);
    double e1 = sub_up(hi, mid), e2 = sub_up(mid, lo);
    double e = (e1 > e2) ? e1 : e2;
    if (e < 0.0) e = 0.0;
    out = mid; rerr = add_up(rerr, e);
}

// ===========================================================================
// 2. Index Tables (6D order: 0:a, 1:b, 2:t1, 3:t2, 4:t3, 5:r_or_tau)
// ===========================================================================
static const int Q2_I[3] = {0,0,1}, Q2_J[3] = {0,1,1};
static const int C2_I[4] = {0,0,0,1}, C2_J[4] = {0,0,1,1}, C2_K[4] = {0,1,1,1};
static int Q2_IDX[2][2], C2_IDX[2][2][2];
static int Q3_IDX[3][3], C3_IDX[3][3][3], Q3_I[6], Q3_J[6], C3_I[10], C3_J[10], C3_K[10];
static int Q5_IDX[5][5], C5_IDX[5][5][5], Q5_I[15], Q5_J[15], C5_I[35], C5_J[35], C5_K[35], C5_IQ[5][15];
static int Q6_IDX[6][6], C6_IDX[6][6][6], Q6_I[21], Q6_J[21], C6_I[56], C6_J[56], C6_K[56];
static int M2_2to5[3], M3_2to5[4], M2_3to5[6], M3_3to5[10], M2_5to6[15], M3_5to6[35];
static int C5_Q2_I5[3][5], C5_Q3_I5[6][5];
static int C6_Q5_R[15], Q6_I5_R[5], C6_I5_RR[5], Q6_RR, C6_RRR;


// Exact dyadic Chebyshev degree-4 folding helper for N-dim monomial x_i x_j x_k x_l:
// Sorts (i,j,k,l) into a<=b<=c<=d and applies exact dyadic identities:
//   a==b==c==d (x^4):       c0 -= 0.125*v; c2[a,a] += v; rem4 += 0.125*|v|
//   a==b==c < d (x^3 y):    c2[a,d] += 0.75*v; rem4 += 0.25*|v|
//   a < b==c==d (x y^3):    c2[a,b] += 0.75*v; rem4 += 0.25*|v|
//   a==b < c==d (x^2 y^2):  c0 -= 0.25*v; c2[a,a] += 0.5*v; c2[c,c] += 0.5*v; rem4 += 0.25*|v|
//   a==b < c < d (x^2 y z): c2[c,d] += 0.5*v; rem4 += 0.5*|v|
//   a < b==c < d (x y^2 z): c2[a,d] += 0.5*v; rem4 += 0.5*|v|
//   a < b < c==d (x y z^2): c2[a,b] += 0.5*v; rem4 += 0.5*|v|
//   a < b < c < d:          rem4 += |v|
[[maybe_unused]] static inline void sort4(int& a, int& b, int& c, int& d) {
    if (a > b) std::swap(a, b);
    if (c > d) std::swap(c, d);
    if (a > c) std::swap(a, c);
    if (b > d) std::swap(b, d);
    if (b > c) std::swap(b, c);
}
// Accumulate exact degree-4 tensor into D4[n_deg4] BEFORE folding so opposite-signed degree-4 terms CANCEL FIRST!!
// Number of degree-4 monomials in 2D = 5, 3D = 15, 5D = 70!
static int D4_2_IDX[2][2][2][2], D4_2_V[5][4];
static int D4_3_IDX[3][3][3][3], D4_3_V[15][4];
static int D4_5_IDX[5][5][5][5], D4_5_V[70][4];
static uint8_t D4_5_IC[5][35], D4_5_QQ[15][15];
struct D4FoldRule5 { double c0_w, q1_w, q2_w, rem_w; uint8_t q1_idx, q2_idx; };
static D4FoldRule5 D4_5_RULE[70];
static void init_cm3_tables() {
    int id = 0;
    for(int a=0;a<2;++a) for(int b=a;b<2;++b) for(int c=b;c<2;++c) for(int d=c;d<2;++d) {
        D4_2_V[id][0]=a; D4_2_V[id][1]=b; D4_2_V[id][2]=c; D4_2_V[id][3]=d;
        int p[4]={a,b,c,d};
        do { D4_2_IDX[p[0]][p[1]][p[2]][p[3]] = id; } while (std::next_permutation(p, p+4));
        ++id;
    }
    id = 0;
    for(int a=0;a<3;++a) for(int b=a;b<3;++b) for(int c=b;c<3;++c) for(int d=c;d<3;++d) {
        D4_3_V[id][0]=a; D4_3_V[id][1]=b; D4_3_V[id][2]=c; D4_3_V[id][3]=d;
        int p[4]={a,b,c,d};
        do { D4_3_IDX[p[0]][p[1]][p[2]][p[3]] = id; } while (std::next_permutation(p, p+4));
        ++id;
    }
    id = 0;
    for(int a=0;a<5;++a) for(int b=a;b<5;++b) for(int c=b;c<5;++c) for(int d=c;d<5;++d) {
        D4_5_V[id][0]=a; D4_5_V[id][1]=b; D4_5_V[id][2]=c; D4_5_V[id][3]=d;
        int p[4]={a,b,c,d};
        do { D4_5_IDX[p[0]][p[1]][p[2]][p[3]] = id; } while (std::next_permutation(p, p+4));
        ++id;
    }
}

static void init_tables() {
    init_cm3_tables();
    for (int q=0;q<3;++q) Q2_IDX[Q2_I[q]][Q2_J[q]] = Q2_IDX[Q2_J[q]][Q2_I[q]] = q;
    for (int c=0;c<4;++c) { int i=C2_I[c],j=C2_J[c],k=C2_K[c]; C2_IDX[i][j][k]=C2_IDX[i][k][j]=C2_IDX[j][i][k]=C2_IDX[j][k][i]=C2_IDX[k][i][j]=C2_IDX[k][j][i]=c; }
    int q=0; for(int i=0;i<3;++i) for(int j=i;j<3;++j){ Q3_IDX[i][j]=Q3_IDX[j][i]=q; Q3_I[q]=i; Q3_J[q]=j; ++q; }
    int c=0; for(int i=0;i<3;++i) for(int j=i;j<3;++j) for(int k=j;k<3;++k){ C3_IDX[i][j][k]=C3_IDX[i][k][j]=C3_IDX[j][i][k]=C3_IDX[j][k][i]=C3_IDX[k][i][j]=C3_IDX[k][j][i]=c; C3_I[c]=i; C3_J[c]=j; C3_K[c]=k; ++c; }
    q=0; for(int i=0;i<5;++i) for(int j=i;j<5;++j){ Q5_IDX[i][j]=Q5_IDX[j][i]=q; Q5_I[q]=i; Q5_J[q]=j; ++q; }
    c=0; for(int i=0;i<5;++i) for(int j=i;j<5;++j) for(int k=j;k<5;++k){ C5_IDX[i][j][k]=C5_IDX[i][k][j]=C5_IDX[j][i][k]=C5_IDX[j][k][i]=C5_IDX[k][i][j]=C5_IDX[k][j][i]=c; C5_I[c]=i; C5_J[c]=j; C5_K[c]=k; ++c; }
    for(int i=0;i<5;++i) for(int q2=0;q2<15;++q2) C5_IQ[i][q2]=C5_IDX[i][Q5_I[q2]][Q5_J[q2]];
    for(int q2=0;q2<3;++q2) for(int i=0;i<5;++i) C5_Q2_I5[q2][i]=C5_IDX[Q2_I[q2]][Q2_J[q2]][i];
    for(int q3=0;q3<6;++q3) for(int i=0;i<5;++i) C5_Q3_I5[q3][i]=C5_IDX[Q3_I[q3]+2][Q3_J[q3]+2][i];
    q=0; for(int i=0;i<6;++i) for(int j=i;j<6;++j){ Q6_IDX[i][j]=Q6_IDX[j][i]=q; Q6_I[q]=i; Q6_J[q]=j; ++q; }
    c=0; for(int i=0;i<6;++i) for(int j=i;j<6;++j) for(int k=j;k<6;++k){ C6_IDX[i][j][k]=C6_IDX[i][k][j]=C6_IDX[j][i][k]=C6_IDX[j][k][i]=C6_IDX[k][i][j]=C6_IDX[k][j][i]=c; C6_I[c]=i; C6_J[c]=j; C6_K[c]=k; ++c; }
    for(int i=0;i<3;++i) M2_2to5[i]=Q5_IDX[Q2_I[i]][Q2_J[i]];
    for(int i=0;i<4;++i) M3_2to5[i]=C5_IDX[C2_I[i]][C2_J[i]][C2_K[i]];
    for(int i=0;i<6;++i) M2_3to5[i]=Q5_IDX[Q3_I[i]+2][Q3_J[i]+2];
    for(int i=0;i<10;++i) M3_3to5[i]=C5_IDX[C3_I[i]+2][C3_J[i]+2][C3_K[i]+2];
    for(int i=0;i<15;++i){ M2_5to6[i]=Q6_IDX[Q5_I[i]][Q5_J[i]]; C6_Q5_R[i]=C6_IDX[Q5_I[i]][Q5_J[i]][5]; }
    for(int i=0;i<35;++i) M3_5to6[i]=C6_IDX[C5_I[i]][C5_J[i]][C5_K[i]];
    for(int i=0;i<5;++i){ Q6_I5_R[i]=Q6_IDX[i][5]; C6_I5_RR[i]=C6_IDX[i][5][5]; }
    Q6_RR = Q6_IDX[5][5]; C6_RRR = C6_IDX[5][5][5];
    for(int i=0;i<5;++i) for(int c=0;c<35;++c) D4_5_IC[i][c] = (uint8_t)D4_5_IDX[i][C5_I[c]][C5_J[c]][C5_K[c]];
    for(int q1=0;q1<15;++q1) for(int q2=0;q2<15;++q2) D4_5_QQ[q1][q2] = (uint8_t)D4_5_IDX[Q5_I[q1]][Q5_J[q1]][Q5_I[q2]][Q5_J[q2]];
    for(int id=0;id<70;++id) {
        int p0=D4_5_V[id][0], p1=D4_5_V[id][1], p2=D4_5_V[id][2], p3=D4_5_V[id][3];
        D4FoldRule5 f = {0.0, 0.0, 0.0, 1.0, 0, 0};
        if (p0==p3) { f = {-0.125, 1.0, 0.0, 0.125, (uint8_t)Q5_IDX[p0][p0], 0}; }
        else if (p0==p2) { f = {0.0, 0.75, 0.0, 0.25, (uint8_t)Q5_IDX[p0][p3], 0}; }
        else if (p1==p3) { f = {0.0, 0.75, 0.0, 0.25, (uint8_t)Q5_IDX[p0][p1], 0}; }
        else if (p0==p1 && p2==p3) { f = {-0.25, 0.5, 0.5, 0.25, (uint8_t)Q5_IDX[p0][p0], (uint8_t)Q5_IDX[p2][p2]}; }
        else if (p0==p1) { f = {0.0, 0.5, 0.0, 0.5, (uint8_t)Q5_IDX[p2][p3], 0}; }
        else if (p1==p2) { f = {0.0, 0.5, 0.0, 0.5, (uint8_t)Q5_IDX[p0][p3], 0}; }
        else if (p2==p3) { f = {0.0, 0.5, 0.0, 0.5, (uint8_t)Q5_IDX[p0][p1], 0}; }
        D4_5_RULE[id] = f;
    }
}

// ===========================================================================
// 3. Pure-Polynomial Exact 1D Radial TM3_1D (deg 22 in r, ZERO exp()!)
// ===========================================================================
struct TM3_1D {
    double c0, c1, c2, c3, rlo, rhi;
    TM3_1D() : c0(0), c1(0), c2(0), c3(0), rlo(0), rhi(0) {}
    inline double b1() const { return std::fabs(c1); }
    inline double b2() const { return std::fabs(c2); }
    inline double b3() const { return std::fabs(c3); }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
};

static inline double iv_abs_max(Iv a) { return std::max(std::fabs(a.lo), std::fabs(a.hi)); }

struct RadCtx {
    static constexpr int RMAX_M = 2 * MAX_KT;
    Iv xmp[RMAX_M + 1], xivp[RMAX_M + 1], psa[MAX_KT + 1], hp[8];
    bool tau_mode;
    int slab_idx;
    static inline double binom_exact(int m, int k) {
        double r = 1.0;
        for (int i = 1; i <= k; ++i) r = (r * (double)(m - i + 1)) / (double)i;
        return r;
    }
    RadCtx(double xm, double hx, bool tm) : tau_mode(tm), slab_idx(-1) {
        hp[0] = Iv(1.0); hp[1] = Iv(hx);
        for (int k = 2; k <= 7; ++k) hp[k] = iv_mul(hp[k-1], hp[1]);
        if (!tm) slab_idx = pick_recenter_slab(xm);
        if (slab_idx >= 0) {
            double r0 = RECENTER_SLABS[slab_idx].r0;
            Iv dm_iv(sub_dn(xm, r0), sub_up(xm, r0));
            Iv d_iv(sub_dn(sub_dn(xm, hx), r0), sub_up(add_up(xm, hx), r0));
            xmp[0] = Iv(1.0); xivp[0] = Iv(1.0);
            for (int m = 1; m <= RMAX_M; ++m) {
                xmp[m] = iv_mul(xmp[m-1], dm_iv);
                xivp[m] = iv_mul(xivp[m-1], d_iv);
            }
        } else {
            Iv x_iv(sub_dn(xm, hx), add_up(xm, hx));
            xmp[0] = Iv(1.0); xivp[0] = Iv(1.0);
            for (int m = 1; m <= RMAX_M; ++m) {
                xmp[m] = iv_mul(xmp[m-1], Iv(xm));
                xivp[m] = iv_mul(xivp[m-1], x_iv);
            }
            psa[0] = Iv(1.0);
            for (int k = 1; k <= MAX_KT; ++k) psa[k] = iv_mul(psa[k-1], Iv(DOD_SA_SQ));
        }
    }
    // Exact CM3 projection of sum_{k=0}^6 a_k t^k + rem7 * t^7 on t in [-1, 1]:
    //   t^4 = (-1/8 + t^2) + (1/8) T_4(t)
    //   t^5 = (-5/16 t + 5/4 t^3) + (1/16) T_5(t)
    //   t^6 = (-5/32 + 15/16 t^2) + (3/16) T_4(t) + (1/32) T_6(t)
    // All fractions are exact dyadic binary64 constants!
    static inline TM3_1D finish_cm3(const Iv a[7], Iv rem7) {
        Iv q0 = iv_sub(a[0], iv_add(iv_mul(Iv(0.125), a[4]), iv_mul(Iv(0.15625), a[6])));
        Iv q1 = iv_sub(a[1], iv_mul(Iv(0.3125), a[5]));
        Iv q2 = iv_add(a[2], iv_add(a[4], iv_mul(Iv(0.9375), a[6])));
        Iv q3 = iv_add(a[3], iv_mul(Iv(1.25), a[5]));
        Iv cT4 = iv_add(iv_mul(Iv(0.125), a[4]), iv_mul(Iv(0.1875), a[6]));
        double cheb_err = add_up(add_up(iv_abs_max(cT4), mul_up(0.0625, iv_abs_max(a[5]))),
                                 add_up(mul_up(0.03125, iv_abs_max(a[6])), iv_abs_max(rem7)));
        TM3_1D res; double re = 0.0;
        fold_coeff(q0.lo, q0.hi, res.c0, re);
        fold_coeff(q1.lo, q1.hi, res.c1, re);
        fold_coeff(q2.lo, q2.hi, res.c2, re);
        fold_coeff(q3.lo, q3.hi, res.c3, re);
        double tot = add_up(cheb_err, re);
        res.rlo = -tot; res.rhi = tot;
        return res;
    }
    inline TM3_1D eval_poly_raw(const CertIv* C, int min_k, int max_k) const {
        Iv d[7]; Iv d7(0.0);
        for (int k = min_k; k <= max_k; ++k) {
            if (C[k].lo == 0.0 && C[k].hi == 0.0) continue;
            Iv Ak = iv_mul(Iv(C[k]), psa[k]);
            int m = tau_mode ? (RMAX_M - 2 * k) : (2 * k);
            for (int j = 0; j <= 6 && j <= m; ++j) {
                d[j] = iv_add(d[j], iv_mul(Ak, iv_mul(Iv(binom_exact(m, j)), xmp[m - j])));
            }
            if (m >= 7) d7 = iv_add(d7, iv_mul(Ak, iv_mul(Iv(binom_exact(m, 7)), xivp[m - 7])));
        }
        Iv a[7];
        for (int j = 0; j <= 6; ++j) a[j] = iv_mul(d[j], hp[j]);
        return finish_cm3(a, iv_mul(d7, hp[7]));
    }
    inline TM3_1D eval_poly_slab(const CertIv* B) const {
        Iv d[7]; Iv d7(0.0);
        for (int m = 0; m <= RMAX_M; ++m) {
            if (B[m].lo == 0.0 && B[m].hi == 0.0) continue;
            Iv Am(B[m]);
            for (int j = 0; j <= 6 && j <= m; ++j) {
                d[j] = iv_add(d[j], iv_mul(Am, iv_mul(Iv(binom_exact(m, j)), xmp[m - j])));
            }
            if (m >= 7) d7 = iv_add(d7, iv_mul(Am, iv_mul(Iv(binom_exact(m, 7)), xivp[m - 7])));
        }
        Iv a[7];
        for (int j = 0; j <= 6; ++j) a[j] = iv_mul(d[j], hp[j]);
        return finish_cm3(a, iv_mul(d7, hp[7]));
    }
    inline TM3_1D eval_e(int e_idx, const CertIv* C) const {
        if (slab_idx >= 0) return eval_poly_slab(RECENTER_SLABS[slab_idx].e_poly[e_idx]);
        return eval_poly_raw(C, 0, MAX_KT);
    }
    inline TM3_1D eval_s(int g_idx, const SteinGroup& G) const {
        if (slab_idx >= 0) return eval_poly_slab(RECENTER_SLABS[slab_idx].s_poly[g_idx]);
        return eval_poly_raw(G.c, G.min_kt, G.max_kt);
    }
};

// ===========================================================================
// 4. Higham-gamma_n Single-Pass FE_UPWARD Sub-Taylor Models (2D, 3D, 5D, 6D)
// ===========================================================================
struct TM3_2D {
    double c0, c1[2], c2[3], c3[4], rlo, rhi;
    TM3_2D() : c0(0), rlo(0), rhi(0) { c1[0]=c1[1]=0; c2[0]=c2[1]=c2[2]=0; c3[0]=c3[1]=c3[2]=c3[3]=0; }
    static TM3_2D var(double mid, double hw, int idx) { TM3_2D r; r.c0 = mid; r.c1[idx] = hw; return r; }
    inline double b1() const { return add_up(std::fabs(c1[0]), std::fabs(c1[1])); }
    inline double b2() const { return add_up(add_up(std::fabs(c2[0]), std::fabs(c2[1])), std::fabs(c2[2])); }
    inline double b3() const { return add_up(add_up(std::fabs(c3[0]), std::fabs(c3[1])), add_up(std::fabs(c3[2]), std::fabs(c3[3]))); }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
};
static inline TM3_2D add2(const TM3_2D& a, const TM3_2D& b) {
    TM3_2D r;
    r.c0 = a.c0 + b.c0;
    for(int i=0;i<2;++i) r.c1[i] = a.c1[i] + b.c1[i];
    for(int q=0;q<3;++q) r.c2[q] = a.c2[q] + b.c2[q];
    for(int c=0;c<4;++c) r.c3[c] = a.c3[c] + b.c3[c];
    double mag = add_up(add_up(std::fabs(a.c0), std::fabs(b.c0)), add_up(add_up(a.b1(), b.b1()), add_up(add_up(a.b2(), b.b2()), add_up(a.b3(), b.b3()))));
    double re = add_up(mul_up(1.0e-14, mag), 1.0e-290);
    r.rlo = sub_dn(add_dn(a.rlo, b.rlo), re); r.rhi = add_up(add_up(a.rhi, b.rhi), re); return r;
}
static inline TM3_2D scale2_iv(const TM3_2D& t, Iv s) {
    TM3_2D r; double re = 0.0;
    Iv p = iv_mul(Iv(t.c0), s); fold_coeff(p.lo, p.hi, r.c0, re);
    for(int i=0;i<2;++i){ p = iv_mul(Iv(t.c1[i]), s); fold_coeff(p.lo, p.hi, r.c1[i], re); }
    for(int q=0;q<3;++q){ p = iv_mul(Iv(t.c2[q]), s); fold_coeff(p.lo, p.hi, r.c2[q], re); }
    for(int c=0;c<4;++c){ p = iv_mul(Iv(t.c3[c]), s); fold_coeff(p.lo, p.hi, r.c3[c], re); }
    Iv rr = iv_mul(Iv(t.rlo, t.rhi), s);
    r.rlo = sub_dn(rr.lo, re); r.rhi = add_up(rr.hi, re); return r;
}
static inline TM3_2D mul2(const TM3_2D& a, const TM3_2D& b) {
    TM3_2D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<2;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<3;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<2;++i) for(int j=0;j<2;++j) r.c2[Q2_IDX[i][j]] += a.c1[i]*b.c1[j];
    for(int c=0;c<4;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
    for(int i=0;i<2;++i) for(int q=0;q<3;++q) r.c3[C2_IDX[i][Q2_I[q]][Q2_J[q]]] += a.c1[i]*b.c2[q] + a.c2[q]*b.c1[i];
    // Exact deg-4 accumulation + Chebyshev folding!
    double d4[5] = {};
    for(int i=0;i<2;++i) for(int c=0;c<4;++c) d4[D4_2_IDX[i][C2_I[c]][C2_J[c]][C2_K[c]]] += a.c1[i]*b.c3[c] + a.c3[c]*b.c1[i];
    for(int q1=0;q1<3;++q1) for(int q2=0;q2<3;++q2) d4[D4_2_IDX[Q2_I[q1]][Q2_J[q1]][Q2_I[q2]][Q2_J[q2]]] += a.c2[q1]*b.c2[q2];
    double rem4 = 0.0;
    for(int id=0;id<5;++id) {
        double v = d4[id];
        int p0=D4_2_V[id][0], p1=D4_2_V[id][1], p2=D4_2_V[id][2], p3=D4_2_V[id][3];
        if (p0==p3) { r.c0 -= 0.125*v; r.c2[Q2_IDX[p0][p0]] += v; rem4 = add_up(rem4, mul_up(0.125, std::fabs(v))); }
        else if (p0==p2) { r.c2[Q2_IDX[p0][p3]] += 0.75*v; rem4 = add_up(rem4, mul_up(0.25, std::fabs(v))); }
        else if (p1==p3) { r.c2[Q2_IDX[p0][p1]] += 0.75*v; rem4 = add_up(rem4, mul_up(0.25, std::fabs(v))); }
        else { r.c0 -= 0.25*v; r.c2[Q2_IDX[p0][p0]] += 0.5*v; r.c2[Q2_IDX[p2][p2]] += 0.5*v; rem4 = add_up(rem4, mul_up(0.25, std::fabs(v))); }
    }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord = add_up(rem4, add_up(mul_up(a2,b3), add_up(mul_up(a3,b2), mul_up(a3,b3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM3_2D inv_sqrt2(const TM3_2D& x) {
    Iv Ivx = x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inverse hull"); double x0 = x.c0; TM3_2D dx = x; dx.c0 = 0.0;
    TM3_2D dx2 = mul2(dx, dx), dx3 = mul2(dx2, dx);
    Iv s0=iv_sqrt(Iv(x0)), s03=iv_mul(Iv(x0),s0), s05=iv_mul(s03,Iv(x0)), s07=iv_mul(s05,Iv(x0));
    Iv f0=iv_div_pos(Iv(1),s0), f1=iv_neg(iv_div_pos(Iv(0.5),s03)), f2=iv_div_pos(Iv(0.375),s05), f3=iv_neg(iv_div_pos(Iv(0.3125),s07));
    Iv rem4 = iv_mul(iv_div_pos(Iv(35.0/128.0), iv_mul(iv_mul(iv_sqr(Ivx),iv_sqr(Ivx)), iv_sqrt(Ivx))), iv_sqr(iv_sqr(dx.range())));
    TM3_2D r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re); r.rlo=-re; r.rhi=re;
    r = add2(r, scale2_iv(dx,f1)); r = add2(r, scale2_iv(dx2,f2)); r = add2(r, scale2_iv(dx3,f3));
    r.rlo = add_dn(r.rlo, rem4.lo); r.rhi = add_up(r.rhi, rem4.hi); return r;
}

struct TM3_3D {
    double c0, c1[3], c2[6], c3[10], rlo, rhi;
    TM3_3D() : c0(0), rlo(0), rhi(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    static TM3_3D var(double mid, double hw, int idx) { TM3_3D r; r.c0 = mid; r.c1[idx] = hw; return r; }
    inline double b1() const { double s=0; for(int i=0;i<3;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double b2() const { double s=0; for(int q=0;q<6;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double b3() const { double s=0; for(int c=0;c<10;++c) s=add_up(s,std::fabs(c3[c])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
};
static inline TM3_3D add3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D r;
    r.c0 = a.c0 + b.c0;
    for(int i=0;i<3;++i) r.c1[i] = a.c1[i] + b.c1[i];
    for(int q=0;q<6;++q) r.c2[q] = a.c2[q] + b.c2[q];
    for(int c=0;c<10;++c) r.c3[c] = a.c3[c] + b.c3[c];
    double mag = add_up(add_up(std::fabs(a.c0), std::fabs(b.c0)), add_up(add_up(a.b1(), b.b1()), add_up(add_up(a.b2(), b.b2()), add_up(a.b3(), b.b3()))));
    double re = add_up(mul_up(1.0e-14, mag), 1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_3D sub3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D nb=b; nb.c0=-b.c0; for(int i=0;i<3;++i)nb.c1[i]=-b.c1[i]; for(int q=0;q<6;++q)nb.c2[q]=-b.c2[q]; for(int c=0;c<10;++c)nb.c3[c]=-b.c3[c];
    nb.rlo=-b.rhi; nb.rhi=-b.rlo; return add3(a,nb);
}
static inline TM3_3D scale3_exact(const TM3_3D& a, double s) {
    TM3_3D r; r.c0=a.c0*s;
    for(int i=0;i<3;++i) r.c1[i]=a.c1[i]*s;
    for(int q=0;q<6;++q) r.c2[q]=a.c2[q]*s;
    for(int c=0;c<10;++c) r.c3[c]=a.c3[c]*s;
    double at=add_up(std::fabs(a.c0),add_up(a.b1(),add_up(a.b2(),a.b3())));
    double re=add_up(mul_up(1.0e-14, mul_up(at, std::fabs(s))), 1.0e-290);
    Iv rr=iv_mul(Iv(a.rlo,a.rhi),Iv(s)); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline TM3_3D scale3_iv(const TM3_3D& t, Iv s) {
    TM3_3D r; double re = 0.0;
    Iv p = iv_mul(Iv(t.c0), s); fold_coeff(p.lo, p.hi, r.c0, re);
    for(int i=0;i<3;++i){ p = iv_mul(Iv(t.c1[i]), s); fold_coeff(p.lo, p.hi, r.c1[i], re); }
    for(int q=0;q<6;++q){ p = iv_mul(Iv(t.c2[q]), s); fold_coeff(p.lo, p.hi, r.c2[q], re); }
    for(int c=0;c<10;++c){ p = iv_mul(Iv(t.c3[c]), s); fold_coeff(p.lo, p.hi, r.c3[c], re); }
    Iv rr = iv_mul(Iv(t.rlo, t.rhi), s);
    r.rlo = sub_dn(rr.lo, re); r.rhi = add_up(rr.hi, re); return r;
}
static inline TM3_3D mul3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<3;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<6;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<3;++i) for(int j=0;j<3;++j) r.c2[Q3_IDX[i][j]] += a.c1[i]*b.c1[j];
    for(int c=0;c<10;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
    for(int i=0;i<3;++i) for(int q=0;q<6;++q) r.c3[C3_IDX[i][Q3_I[q]][Q3_J[q]]] += a.c1[i]*b.c2[q] + a.c2[q]*b.c1[i];
    double d4[15] = {};
    for(int i=0;i<3;++i) for(int c=0;c<10;++c) d4[D4_3_IDX[i][C3_I[c]][C3_J[c]][C3_K[c]]] += a.c1[i]*b.c3[c] + a.c3[c]*b.c1[i];
    for(int q1=0;q1<6;++q1) for(int q2=0;q2<6;++q2) d4[D4_3_IDX[Q3_I[q1]][Q3_J[q1]][Q3_I[q2]][Q3_J[q2]]] += a.c2[q1]*b.c2[q2];
    double rem4 = 0.0;
    for(int id=0;id<15;++id) {
        double v = d4[id];
        int p0=D4_3_V[id][0], p1=D4_3_V[id][1], p2=D4_3_V[id][2], p3=D4_3_V[id][3];
        if (p0==p3) { r.c0 -= 0.125*v; r.c2[Q3_IDX[p0][p0]] += v; rem4 = add_up(rem4, mul_up(0.125, std::fabs(v))); }
        else if (p0==p2) { r.c2[Q3_IDX[p0][p3]] += 0.75*v; rem4 = add_up(rem4, mul_up(0.25, std::fabs(v))); }
        else if (p1==p3) { r.c2[Q3_IDX[p0][p1]] += 0.75*v; rem4 = add_up(rem4, mul_up(0.25, std::fabs(v))); }
        else if (p0==p1 && p2==p3) { r.c0 -= 0.25*v; r.c2[Q3_IDX[p0][p0]] += 0.5*v; r.c2[Q3_IDX[p2][p2]] += 0.5*v; rem4 = add_up(rem4, mul_up(0.25, std::fabs(v))); }
        else if (p0==p1) { r.c2[Q3_IDX[p2][p3]] += 0.5*v; rem4 = add_up(rem4, mul_up(0.5, std::fabs(v))); }
        else if (p1==p2) { r.c2[Q3_IDX[p0][p3]] += 0.5*v; rem4 = add_up(rem4, mul_up(0.5, std::fabs(v))); }
        else if (p2==p3) { r.c2[Q3_IDX[p0][p1]] += 0.5*v; rem4 = add_up(rem4, mul_up(0.5, std::fabs(v))); }
        else { rem4 = add_up(rem4, std::fabs(v)); }
    }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord = add_up(rem4, add_up(mul_up(a2,b3), add_up(mul_up(a3,b2), mul_up(a3,b3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM3_3D inv3(const TM3_3D& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inverse hull"); double x0=x.c0; TM3_3D dx=x; dx.c0=0; TM3_3D dx2=mul3(dx,dx), dx3=mul3(dx2,dx);
    Iv x0i(x0), x02=iv_sqr(x0i), x03=iv_mul(x02,x0i), x04=iv_sqr(x02);
    Iv f0=iv_div_pos(Iv(1),x0i), f1=iv_neg(iv_div_pos(Iv(1),x02)), f2=iv_div_pos(Iv(1),x03), f3=iv_neg(iv_div_pos(Iv(1),x04));
    Iv rem4=iv_mul(iv_div_pos(Iv(1),iv_mul(iv_sqr(iv_sqr(Ivx)),Ivx)), iv_sqr(iv_sqr(dx.range())));
    TM3_3D r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re); r.rlo=-re; r.rhi=re;
    r=add3(r,scale3_iv(dx,f1)); r=add3(r,scale3_iv(dx2,f2)); r=add3(r,scale3_iv(dx3,f3));
    r.rlo=add_dn(r.rlo,rem4.lo); r.rhi=add_up(r.rhi,rem4.hi); return r;
}

struct TM3_5D {
    double c0, c1[5], c2[15], c3[35], rlo, rhi;
    TM3_5D() : c0(0), rlo(0), rhi(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    inline double b1() const { double s=0; for(int i=0;i<5;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double b2() const { double s=0; for(int q=0;q<15;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double b3() const { double s=0; for(int c=0;c<35;++c) s=add_up(s,std::fabs(c3[c])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
};
static inline TM3_5D promote2to5(const TM3_2D& a) {
    TM3_5D r; r.c0=a.c0; r.rlo=a.rlo; r.rhi=a.rhi; r.c1[0]=a.c1[0]; r.c1[1]=a.c1[1];
    for(int q=0;q<3;++q) r.c2[M2_2to5[q]]=a.c2[q];
    for(int c=0;c<4;++c) r.c3[M3_2to5[c]]=a.c3[c];
    return r;
}
static inline TM3_5D promote3to5(const TM3_3D& a) {
    TM3_5D r; r.c0=a.c0; r.rlo=a.rlo; r.rhi=a.rhi;
    for(int i=0;i<3;++i) r.c1[i+2]=a.c1[i];
    for(int q=0;q<6;++q) r.c2[M2_3to5[q]]=a.c2[q];
    for(int c=0;c<10;++c) r.c3[M3_3to5[c]]=a.c3[c];
    return r;
}
static inline TM3_5D add5(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 + b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c1[i] + b.c1[i];
    for(int q=0;q<15;++q) r.c2[q] = a.c2[q] + b.c2[q];
    for(int c=0;c<35;++c) r.c3[c] = a.c3[c] + b.c3[c];
    double mag = add_up(add_up(std::fabs(a.c0), std::fabs(b.c0)), add_up(add_up(a.b1(), b.b1()), add_up(add_up(a.b2(), b.b2()), add_up(a.b3(), b.b3()))));
    double re = add_up(mul_up(1.0e-14, mag), 1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_5D neg5(const TM3_5D& a) {
    TM3_5D r=a; r.c0=-a.c0; for(int i=0;i<5;++i)r.c1[i]=-a.c1[i]; for(int q=0;q<15;++q)r.c2[q]=-a.c2[q]; for(int c=0;c<35;++c)r.c3[c]=-a.c3[c];
    r.rlo=-a.rhi; r.rhi=-a.rlo; return r;
}
[[maybe_unused]] static inline TM3_5D scale5_iv(const TM3_5D& t, Iv s) {
    TM3_5D r; double re = 0.0;
    Iv p = iv_mul(Iv(t.c0), s); fold_coeff(p.lo, p.hi, r.c0, re);
    for(int i=0;i<5;++i){ p = iv_mul(Iv(t.c1[i]), s); fold_coeff(p.lo, p.hi, r.c1[i], re); }
    for(int q=0;q<15;++q){ p = iv_mul(Iv(t.c2[q]), s); fold_coeff(p.lo, p.hi, r.c2[q], re); }
    for(int c=0;c<35;++c){ p = iv_mul(Iv(t.c3[c]), s); fold_coeff(p.lo, p.hi, r.c3[c], re); }
    Iv rr = iv_mul(Iv(t.rlo, t.rhi), s);
    r.rlo = sub_dn(rr.lo, re); r.rhi = add_up(rr.hi, re); return r;
}
static inline double fold_d4_5d(TM3_5D& r, const double d4[70]);
// Accumulate mul_2d_3d(a, b) into dst + exact un-folded d4[70] tensor (cancels across i=0..5 and (p,d)!)
static inline void acc_mul_2d_3d_d4(TM3_5D& dst, double dst_d4[70], const TM3_2D& a, const TM3_3D& b, double s) {
    if (s == 0.0) return;
    double sa0 = s * a.c0;
    dst.c0 += sa0 * b.c0;
    for(int i=0;i<2;++i) dst.c1[i] += (s * a.c1[i]) * b.c0;
    for(int j=0;j<3;++j) dst.c1[j+2] += sa0 * b.c1[j];
    for(int q=0;q<3;++q) dst.c2[M2_2to5[q]] += (s * a.c2[q]) * b.c0;
    for(int q=0;q<6;++q) dst.c2[M2_3to5[q]] += sa0 * b.c2[q];
    for(int i=0;i<2;++i) { double sai = s * a.c1[i]; for(int j=0;j<3;++j) dst.c2[Q5_IDX[i][j+2]] += sai * b.c1[j]; }
    for(int c=0;c<4;++c) dst.c3[M3_2to5[c]] += (s * a.c3[c]) * b.c0;
    for(int c=0;c<10;++c) dst.c3[M3_3to5[c]] += sa0 * b.c3[c];
    for(int i=0;i<2;++i) { double sai = s * a.c1[i]; for(int q=0;q<6;++q) dst.c3[C5_IDX[i][Q3_I[q]+2][Q3_J[q]+2]] += sai * b.c2[q]; }
    for(int q=0;q<3;++q) { double saq = s * a.c2[q]; for(int j=0;j<3;++j) dst.c3[C5_IDX[Q2_I[q]][Q2_J[q]][j+2]] += saq * b.c1[j]; }
    // Exact degree-4 mixed terms into dst_d4[70] (ONLY 50 ops!!):
    for(int i=0;i<2;++i) {
        double sai = s * a.c1[i];
        for(int c=0;c<10;++c) dst_d4[D4_5_IDX[i][C3_I[c]+2][C3_J[c]+2][C3_K[c]+2]] += sai * b.c3[c];
    }
    for(int q1=0;q1<3;++q1) {
        double saq = s * a.c2[q1];
        for(int q2=0;q2<6;++q2) dst_d4[D4_5_IDX[Q2_I[q1]][Q2_J[q1]][Q3_I[q2]+2][Q3_J[q2]+2]] += saq * b.c2[q2];
    }
    for(int c=0;c<4;++c) {
        double sac = s * a.c3[c];
        for(int j=0;j<3;++j) dst_d4[D4_5_IDX[C2_I[c]][C2_J[c]][C2_K[c]][j+2]] += sac * b.c1[j];
    }
    double as = std::fabs(s);
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    // Only degree 5 & 6 go into hi_ord (degree 4 is exact in dst_d4!!):
    double hi_56 = add_up(mul_up(a2,b3), add_up(mul_up(a3,b2), mul_up(a3,b3)));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=mul_up(as, add_up(add_up(hi_56,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag())))));
    dst.rlo = sub_dn(dst.rlo, rem);
    dst.rhi = add_up(dst.rhi, rem);
}
static inline TM3_5D mul_2d_3d(const TM3_2D& a, const TM3_3D& b) {
    TM3_5D r; double d4[70] = {};
    acc_mul_2d_3d_d4(r, d4, a, b, 1.0);
    double rem4 = fold_d4_5d(r, d4);
    r.rlo = sub_dn(r.rlo, rem4); r.rhi = add_up(r.rhi, rem4);
    return r;
}
static inline TM3_5D mul_2d_5d(const TM3_2D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0 * b.c1[i];
    for(int i=0;i<2;++i) r.c1[i] += a.c1[i] * b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0 * b.c2[q];
    for(int q=0;q<3;++q) r.c2[M2_2to5[q]] += a.c2[q] * b.c0;
    for(int i=0;i<2;++i) { double ai = a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]] += ai * b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c] = a.c0 * b.c3[c];
    for(int c=0;c<4;++c) r.c3[M3_2to5[c]] += a.c3[c] * b.c0;
    for(int i=0;i<2;++i) {
        const int* ciq = C5_IQ[i]; double ai = a.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += ai * b.c2[q];
    }
    for(int q=0;q<3;++q) {
        double aq = a.c2[q];
        for(int j=0;j<5;++j) r.c3[C5_Q2_I5[q][j]] += aq * b.c1[j];
    }
    double d4[70] = {};
    for(int i=0;i<2;++i) { const uint8_t* row=D4_5_IC[i]; double ai=a.c1[i]; for(int c=0;c<35;++c) d4[row[c]] += ai * b.c3[c]; }
    for(int c=0;c<4;++c) { double ac=a.c3[c]; int c0=C2_I[c],c1=C2_J[c],c2=C2_K[c]; for(int j=0;j<5;++j) d4[D4_5_IDX[c0][c1][c2][j]] += ac * b.c1[j]; }
    for(int q1=0;q1<3;++q1) { const uint8_t* row=D4_5_QQ[M2_2to5[q1]]; double aq=a.c2[q1]; for(int q2=0;q2<15;++q2) d4[row[q2]] += aq * b.c2[q2]; }
    double rem4 = fold_d4_5d(r, d4);
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(rem4, add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D mul_3d_5d(const TM3_3D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0 * b.c1[i];
    for(int i=0;i<3;++i) r.c1[i+2] += a.c1[i] * b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0 * b.c2[q];
    for(int q=0;q<6;++q) r.c2[M2_3to5[q]] += a.c2[q] * b.c0;
    for(int i=0;i<3;++i) { double ai = a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i+2][j]] += ai * b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c] = a.c0 * b.c3[c];
    for(int c=0;c<10;++c) r.c3[M3_3to5[c]] += a.c3[c] * b.c0;
    for(int i=0;i<3;++i) {
        const int* ciq = C5_IQ[i+2]; double ai = a.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += ai * b.c2[q];
    }
    for(int q=0;q<6;++q) {
        double aq = a.c2[q];
        for(int j=0;j<5;++j) r.c3[C5_Q3_I5[q][j]] += aq * b.c1[j];
    }
    double d4[70] = {};
    for(int i=0;i<3;++i) { const uint8_t* row=D4_5_IC[i+2]; double ai=a.c1[i]; for(int c=0;c<35;++c) d4[row[c]] += ai * b.c3[c]; }
    for(int c=0;c<10;++c) { double ac=a.c3[c]; int c0=C3_I[c]+2,c1=C3_J[c]+2,c2=C3_K[c]+2; for(int j=0;j<5;++j) d4[D4_5_IDX[c0][c1][c2][j]] += ac * b.c1[j]; }
    for(int q1=0;q1<6;++q1) { const uint8_t* row=D4_5_QQ[M2_3to5[q1]]; double aq=a.c2[q1]; for(int q2=0;q2<15;++q2) d4[row[q2]] += aq * b.c2[q2]; }
    double rem4 = fold_d4_5d(r, d4);
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(rem4, add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline double fold_d4_5d(TM3_5D& r, const double d4[70]) {
    double rem4 = 0.0;
    for(int id=0;id<70;++id) {
        double v = d4[id];
        const D4FoldRule5& f = D4_5_RULE[id];
        r.c0 += f.c0_w * v;
        r.c2[f.q1_idx] += f.q1_w * v;
        r.c2[f.q2_idx] += f.q2_w * v;
        rem4 = add_up(rem4, mul_up(f.rem_w, std::fabs(v)));
    }
    return rem4;
}
static inline TM3_5D mul5(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]] += ai*b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
    for(int i=0;i<5;++i){
        const int* ciq=C5_IQ[i]; double ai=a.c1[i], bi=b.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += ai*b.c2[q] + a.c2[q]*bi;
    }
    double d4[70] = {};
    for(int i=0;i<5;++i){ const uint8_t* row=D4_5_IC[i]; double ai=a.c1[i], bi=b.c1[i]; for(int c=0;c<35;++c) d4[row[c]] += ai*b.c3[c] + a.c3[c]*bi; }
    for(int q1=0;q1<15;++q1){ const uint8_t* row=D4_5_QQ[q1]; double aq=a.c2[q1]; for(int q2=0;q2<15;++q2) d4[row[q2]] += aq*b.c2[q2]; }
    double rem4 = fold_d4_5d(r, d4);
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord = add_up(rem4, add_up(mul_up(a2,b3), add_up(mul_up(a3,b2), mul_up(a3,b3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D sqr5(const TM3_5D& a) {
    TM3_5D r;
    r.c0 = a.c0 * a.c0;
    double two_c0 = 2.0 * a.c0;
    for(int i=0;i<5;++i) r.c1[i] = two_c0 * a.c1[i];
    for(int q=0;q<15;++q) r.c2[q] = two_c0 * a.c2[q];
    for(int i=0;i<5;++i){
        double ai = a.c1[i];
        r.c2[Q5_IDX[i][i]] += ai * ai;
        double two_ai = 2.0 * ai;
        for(int j=i+1;j<5;++j) r.c2[Q5_IDX[i][j]] += two_ai * a.c1[j];
    }
    for(int c=0;c<35;++c) r.c3[c] = two_c0 * a.c3[c];
    for(int i=0;i<5;++i){
        const int* ciq = C5_IQ[i]; double two_ai = 2.0 * a.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += two_ai * a.c2[q];
    }
    double d4[70] = {};
    for(int i=0;i<5;++i){ const uint8_t* row=D4_5_IC[i]; double two_ai=2.0*a.c1[i]; for(int c=0;c<35;++c) d4[row[c]] += two_ai*a.c3[c]; }
    for(int q1=0;q1<15;++q1){
        const uint8_t* row=D4_5_QQ[q1]; double aq=a.c2[q1];
        d4[row[q1]] += aq*aq;
        double two_aq = 2.0*aq;
        for(int q2=q1+1;q2<15;++q2) d4[row[q2]] += two_aq*a.c2[q2];
    }
    double rem4 = fold_d4_5d(r, d4);
    double a1=a.b1(), a2=a.b2(), a3=a.b3();
    double hi_ord = add_up(rem4, add_up(mul_up(2.0, mul_up(a2, a3)), mul_up(a3, a3)));
    double at = add_up(std::fabs(a.c0), add_up(a1, add_up(a2, a3)));
    double re = add_up(mul_up(3.0e-13, mul_up(at, at)), 1.0e-280);
    double rm = a.rmag();
    double rem = add_up(add_up(hi_ord, re), add_up(mul_up(2.0, mul_up(rm, at)), mul_up(rm, rm)));
    r.rlo = -rem; r.rhi = rem; return r;
}

static inline TM3_5D mul5_nod4(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]] += ai*b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
    for(int i=0;i<5;++i){
        const int* ciq=C5_IQ[i]; double ai=a.c1[i], bi=b.c1[i];
        for(int q=0;q<15;++q) r.c3[ciq[q]] += ai*b.c2[q] + a.c2[q]*bi;
    }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord = add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)), add_up(mul_up(a2,b2), add_up(mul_up(a2,b3), add_up(mul_up(a3,b2), mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
struct TM2_5D {
    double c0, c1[5], c2[15], rlo, rhi, l1;
    TM2_5D() : c0(0), rlo(0), rhi(0), l1(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); }
    inline double b1() const { double s=0; for(int i=0;i<5;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double b2() const { double s=0; for(int q=0;q<15;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo),std::fabs(rhi)); }
};
struct TM1_5D {
    double c0, c1[5], rlo, rhi, l1;
    TM1_5D() : c0(0), rlo(0), rhi(0), l1(0) { std::memset(c1,0,sizeof(c1)); }
    inline double b1() const { double s=0; for(int i=0;i<5;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo),std::fabs(rhi)); }
};
static inline void acc_scaled5_d(TM3_5D& dst, double& dst_l1, const TM3_5D& src, double s) {
    if (s == 0.0) return;
    dst.c0 += s * src.c0;
    for(int i=0;i<5;++i) dst.c1[i] += s * src.c1[i];
    for(int q=0;q<15;++q) dst.c2[q] += s * src.c2[q];
    for(int c=0;c<35;++c) dst.c3[c] += s * src.c3[c];
    double as = std::fabs(s);
    double st = mul_up(as, add_up(std::fabs(src.c0), add_up(src.b1(), add_up(src.b2(), src.b3()))));
    dst_l1 = add_up(dst_l1, st);
    double re = add_up(mul_up(2.0e-14, add_up(st, dst_l1)), 1.0e-290);
    Iv sr = iv_mul(Iv(src.rlo, src.rhi), Iv(s));
    dst.rlo = sub_dn(add_dn(dst.rlo, sr.lo), re);
    dst.rhi = add_up(add_up(dst.rhi, sr.hi), re);
}
static inline void acc_scaled2_d(TM2_5D& dst, const TM3_5D& src, double s) {
    if (s == 0.0) return;
    dst.c0 += s * src.c0;
    for(int i=0;i<5;++i) dst.c1[i] += s * src.c1[i];
    for(int q=0;q<15;++q) dst.c2[q] += s * src.c2[q];
    double as = std::fabs(s);
    double st = mul_up(as, add_up(std::fabs(src.c0), add_up(src.b1(), src.b2())));
    dst.l1 = add_up(dst.l1, st);
    double re = add_up(mul_up(2.0e-14, add_up(st, dst.l1)), 1.0e-290);
    double fold3 = mul_up(as, src.b3());
    Iv sr = iv_mul(Iv(src.rlo, src.rhi), Iv(s));
    dst.rlo = sub_dn(sub_dn(add_dn(dst.rlo, sr.lo), fold3), re);
    dst.rhi = add_up(add_up(add_up(dst.rhi, sr.hi), fold3), re);
}
static inline void acc_scaled1_d(TM1_5D& dst, const TM3_5D& src, double s) {
    if (s == 0.0) return;
    dst.c0 += s * src.c0;
    for(int i=0;i<5;++i) dst.c1[i] += s * src.c1[i];
    double as = std::fabs(s);
    double st = mul_up(as, add_up(std::fabs(src.c0), src.b1()));
    dst.l1 = add_up(dst.l1, st);
    double re = add_up(mul_up(2.0e-14, add_up(st, dst.l1)), 1.0e-290);
    double fold23 = mul_up(as, add_up(src.b2(), src.b3()));
    Iv sr = iv_mul(Iv(src.rlo, src.rhi), Iv(s));
    dst.rlo = sub_dn(sub_dn(add_dn(dst.rlo, sr.lo), fold23), re);
    dst.rhi = add_up(add_up(add_up(dst.rhi, sr.hi), fold23), re);
}
static inline TM3_5D mul5_deg2(const TM2_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]] += ai*b.c1[j]; }
    double a0=std::fabs(a.c0), a1=a.b1(), a2=a.b2();
    double b0=std::fabs(b.c0), b1=b.b1(), b2=b.b2(), b3=b.b3();
    double hi_ord = add_up(mul_up(a0, b3), add_up(mul_up(a1, add_up(b2, b3)), mul_up(a2, add_up(b1, add_up(b2, b3)))));
    double at = add_up(a0, add_up(a1, a2)), bt = add_up(b0, add_up(b1, add_up(b2, b3)));
    double re = add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem = add_up(add_up(hi_ord, re), add_up(mul_up(a.rmag(), bt), add_up(mul_up(at, b.rmag()), mul_up(a.rmag(), b.rmag()))));
    r.rlo = -rem; r.rhi = rem; return r;
}
static inline TM3_5D mul5_deg1(const TM1_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    double a0=std::fabs(a.c0), a1=a.b1();
    double b0=std::fabs(b.c0), b1=b.b1(), b2=b.b2(), b3=b.b3();
    double hi_ord = add_up(mul_up(a0, add_up(b2, b3)), mul_up(a1, add_up(b1, add_up(b2, b3))));
    double at = add_up(a0, a1), bt = add_up(b0, add_up(b1, add_up(b2, b3)));
    double re = add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem = add_up(add_up(hi_ord, re), add_up(mul_up(a.rmag(), bt), add_up(mul_up(at, b.rmag()), mul_up(a.rmag(), b.rmag()))));
    r.rlo = -rem; r.rhi = rem; return r;
}

struct TM3_6D {
    double c0, c1[6], c2[21], c3[56], rlo, rhi, p_l1_bound;
    TM3_6D() : c0(0), rlo(0), rhi(0), p_l1_bound(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    inline void add_rad1d(const TM3_1D& g) {
        double re=0;
        fold_coeff(add_dn(c0,g.c0), add_up(c0,g.c0), c0, re);
        fold_coeff(add_dn(c1[5],g.c1), add_up(c1[5],g.c1), c1[5], re);
        fold_coeff(add_dn(c2[Q6_RR],g.c2), add_up(c2[Q6_RR],g.c2), c2[Q6_RR], re);
        fold_coeff(add_dn(c3[C6_RRR],g.c3), add_up(c3[C6_RRR],g.c3), c3[C6_RRR], re);
        double gt = add_up(std::fabs(g.c0), add_up(g.b1(), add_up(g.b2(), g.b3())));
        p_l1_bound = add_up(p_l1_bound, gt);
        rlo=sub_dn(add_dn(rlo,g.rlo),re); rhi=add_up(add_up(rhi,g.rhi),re);
    }
    inline void add_ang5_rad1(const TM3_5D& a, const TM3_1D& g) {
        c0 += a.c0 * g.c0;
        c1[5] += a.c0 * g.c1;
        c2[Q6_RR] += a.c0 * g.c2;
        c3[C6_RRR] += a.c0 * g.c3;
        for(int i=0;i<5;++i){
            c1[i] += a.c1[i]*g.c0;
            c2[Q6_I5_R[i]] += a.c1[i]*g.c1;
            c3[C6_I5_RR[i]] += a.c1[i]*g.c2;
        }
        for(int q=0;q<15;++q){
            c2[M2_5to6[q]] += a.c2[q]*g.c0;
            c3[C6_Q5_R[q]] += a.c2[q]*g.c1;
        }
        for(int c=0;c<35;++c) c3[M3_5to6[c]] += a.c3[c]*g.c0;

        // Exact CM3 degree-4 Chebyshev folding for a(x0..x4) * g(x5):
        //   x_i x_5^3 = (3/4) x_i x_5 + (1/4) x_i T_3(x_5)
        //   x_i^2 x_5^2 = -1/4 + (1/2) x_i^2 + (1/2) x_5^2 + (1/4) T_2(x_i) T_2(x_5)
        //   x_i x_j x_5^2 = (1/2) x_i x_j + (1/2) x_i x_j T_2(x_5)     (i != j)
        //   x_i^3 x_5 = (3/4) x_i x_5 + (1/4) T_3(x_i) x_5
        //   x_i^2 x_j x_5 = (1/2) x_j x_5 + (1/2) T_2(x_i) x_j x_5     (i != j)
        double rem4 = 0.0;
        for (int i = 0; i < 5; ++i) {
            double v = a.c1[i] * g.c3;
            c2[Q6_I5_R[i]] += 0.75 * v;
            rem4 = add_up(rem4, mul_up(0.25, std::fabs(v)));
        }
        for (int q = 0; q < 15; ++q) {
            double v = a.c2[q] * g.c2;
            if (Q5_I[q] == Q5_J[q]) {
                c0 -= 0.25 * v;
                c2[M2_5to6[q]] += 0.5 * v;
                c2[Q6_RR] += 0.5 * v;
                rem4 = add_up(rem4, mul_up(0.25, std::fabs(v)));
            } else {
                c2[M2_5to6[q]] += 0.5 * v;
                rem4 = add_up(rem4, mul_up(0.5, std::fabs(v)));
            }
        }
        for (int c = 0; c < 35; ++c) {
            double v = a.c3[c] * g.c1;
            int i = C5_I[c], j = C5_J[c], k = C5_K[c];
            if (i == j && j == k) {
                c2[Q6_I5_R[i]] += 0.75 * v;
                rem4 = add_up(rem4, mul_up(0.25, std::fabs(v)));
            } else if (i == j) {
                c2[Q6_I5_R[k]] += 0.5 * v;
                rem4 = add_up(rem4, mul_up(0.5, std::fabs(v)));
            } else if (j == k) {
                c2[Q6_I5_R[i]] += 0.5 * v;
                rem4 = add_up(rem4, mul_up(0.5, std::fabs(v)));
            } else {
                rem4 = add_up(rem4, std::fabs(v));
            }
        }
        double a1=a.b1(),a2=a.b2(),a3=a.b3(),g1=g.b1(),g2=g.b2(),g3=g.b3();
        // Degree 5 & 6 terms: a2*g3 + a3*g2 + a3*g3 (all bounded soundly via L1!)
        double hi_56 = add_up(mul_up(a2, g3), add_up(mul_up(a3, g2), mul_up(a3, g3)));
        double hi_ord = add_up(rem4, hi_56);
        double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),gt=add_up(std::fabs(g.c0),add_up(g1,add_up(g2,g3)));
        double prod = mul_up(at, gt);
        p_l1_bound = add_up(p_l1_bound, prod);
        double re=add_up(mul_up(3.0e-13, add_up(prod, p_l1_bound)), 1.0e-280);
        double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),gt),add_up(mul_up(at,g.rmag()),mul_up(a.rmag(),g.rmag()))));
        rlo=sub_dn(rlo,rem); rhi=add_up(rhi,rem);
    }
    inline double upper_bound() const {
        double u = add_up(c0, rhi);
        for (int i=0;i<6;++i) {
            double a=c2[Q6_IDX[i][i]], b=std::fabs(c1[i]);
            if (a < 0.0 && b < mul_dn(-2.0, a)) u = add_up(u, div_up(mul_up(b, b), mul_dn(-4.0, a)));
            else u = add_up(u, add_up(b, a));
        }
        for (int q=0;q<21;++q) if (Q6_I[q]!=Q6_J[q]) u = add_up(u, std::fabs(c2[q]));
        for (int c=0;c<56;++c) u = add_up(u, std::fabs(c3[c]));
        return u;
    }
    inline double lower_bound() const {
        double l = add_dn(c0, rlo);
        for (int i=0;i<6;++i) {
            double a=c2[Q6_IDX[i][i]], b=std::fabs(c1[i]);
            if (a > 0.0 && b < mul_dn(2.0, a)) l = sub_dn(l, div_up(mul_up(b, b), mul_dn(4.0, a)));
            else l = add_dn(l, sub_dn(a, b));
        }
        for (int q=0;q<21;++q) if (Q6_I[q]!=Q6_J[q]) l = sub_dn(l, std::fabs(c2[q]));
        for (int c=0;c<56;++c) l = sub_dn(l, std::fabs(c3[c]));
        return l;
    }
    inline void dim_scores(double sc[6]) const {
        for(int i=0;i<6;++i) sc[i]=std::fabs(c1[i]);
        for(int q=0;q<21;++q){
            double v=(Q6_I[q]==Q6_J[q])?std::max(0.0,c2[q]):std::fabs(c2[q]);
            sc[Q6_I[q]]=add_up(sc[Q6_I[q]],v); if(Q6_I[q]!=Q6_J[q]) sc[Q6_J[q]]=add_up(sc[Q6_J[q]],v);
        }
        for(int c=0;c<56;++c){
            double v=std::fabs(c3[c]);
            sc[C6_I[c]]=add_up(sc[C6_I[c]],v);
            if(C6_J[c]!=C6_I[c]) sc[C6_J[c]]=add_up(sc[C6_J[c]],v);
            if(C6_K[c]!=C6_J[c]) sc[C6_K[c]]=add_up(sc[C6_K[c]],v);
        }
    }
};

// ===========================================================================
// 5. Full 6D Factored I_h TM3 Evaluation (Finite & Compact Infinite Tail!)
// ===========================================================================
struct Box6 { double lo[6], hi[6]; };

static TM3_6D eval_P_tm3(const Box6& B, bool tau_mode) {
    double mid[6], hw[6];
    for (int d=0;d<6;++d) {
        mid[d] = 0.5*(B.lo[d] + B.hi[d]);
        double h1 = sub_up(B.hi[d], mid[d]), h2 = sub_up(mid[d], B.lo[d]);
        hw[d] = (h1 > h2) ? h1 : h2;
    }
    // u_hat = (a, b, 1) / sqrt(1 + a^2 + b^2):
    TM3_2D a=TM3_2D::var(mid[0],hw[0],0), b=TM3_2D::var(mid[1],hw[1],1);
    TM3_2D one2; one2.c0=1.0;
    TM3_2D ni = inv_sqrt2(add2(one2, add2(mul2(a,a), mul2(b,b))));
    TM3_2D uh[3] = { mul2(a,ni), mul2(b,ni), ni };

    // mu[k] = M6_IV[k] . u_hat (exact outward-rounded M6_IV!) and powers 1..DOD_MAX_ANG_P:
    TM3_2D muP[DOD_MAX_ANG_P + 1][6];
    for (int k=0; k<6; ++k) {
        TM3_2D acc;
        for (int c=0; c<3; ++c) {
            if (M6_IV[k][c].lo != 0.0 || M6_IV[k][c].hi != 0.0)
                acc = add2(acc, scale2_iv(uh[c], Iv(M6_IV[k][c])));
        }
        muP[1][k] = acc;
        for (int p=2; p<=DOD_MAX_ANG_P; ++p) {
            if (p % 2 == 0) muP[p][k] = mul2(muP[p/2][k], muP[p/2][k]);
            else muP[p][k] = mul2(muP[p-1][k], acc);
        }
    }
    TM3_2D i6u2;
    for (int k=0; k<6; ++k) i6u2 = add2(i6u2, muP[6][k]);
#if DOD_MAX_ANG_P >= 10
    TM3_2D i10u2;
    for (int k=0; k<6; ++k) i10u2 = add2(i10u2, muP[10][k]);
#endif
#if DOD_MAX_ANG_P >= 12
    TM3_2D i12u2;
    for (int k=0; k<6; ++k) i12u2 = add2(i12u2, muP[12][k]);
#endif

    // R(t1, t2, t3) in TM3_3D:
    TM3_3D t1=TM3_3D::var(mid[2],hw[2],0), t2=TM3_3D::var(mid[3],hw[3],1), t3=TM3_3D::var(mid[4],hw[4],2);
    TM3_3D t1s=mul3(t1,t1), t2s=mul3(t2,t2), t3s=mul3(t3,t3), one3; one3.c0=1.0;
    TM3_3D iden = inv3(add3(one3, add3(t1s, add3(t2s, t3s))));
    TM3_3D t12=mul3(t1,t2), t13=mul3(t1,t3), t23=mul3(t2,t3);
    TM3_3D R[3][3] = {
        { mul3(sub3(add3(one3,t1s),add3(t2s,t3s)),iden), mul3(scale3_exact(sub3(t12,t3),2.0),iden), mul3(scale3_exact(add3(t13,t2),2.0),iden) },
        { mul3(scale3_exact(add3(t12,t3),2.0),iden), mul3(sub3(add3(one3,t2s),add3(t1s,t3s)),iden), mul3(scale3_exact(sub3(t23,t1),2.0),iden) },
        { mul3(scale3_exact(sub3(t13,t2),2.0),iden), mul3(scale3_exact(add3(t23,t1),2.0),iden), mul3(sub3(add3(one3,t3s),add3(t1s,t2s)),iden) }
    };

    // RM[j][r] = (R @ M6_IV[j])[r], M[i][j] = M6_IV[i] . RM[j], and powers M^1..DOD_MAX_ANG_P:
    TM3_3D RM[6][3];
    for (int j=0; j<6; ++j) {
        for (int r=0; r<3; ++r) {
            TM3_3D acc;
            for (int c=0; c<3; ++c) {
                if (M6_IV[j][c].lo != 0.0 || M6_IV[j][c].hi != 0.0)
                    acc = add3(acc, scale3_iv(R[r][c], Iv(M6_IV[j][c])));
            }
            RM[j][r] = acc;
        }
    }
    TM3_3D MP[DOD_MAX_ANG_P + 1][6][6];
    for (int i=0; i<6; ++i) {
        for (int j=0; j<6; ++j) {
            TM3_3D acc;
            for (int r=0; r<3; ++r) {
                if (M6_IV[i][r].lo != 0.0 || M6_IV[i][r].hi != 0.0)
                    acc = add3(acc, scale3_iv(RM[j][r], Iv(M6_IV[i][r])));
            }
            MP[1][i][j] = acc;
            for (int d=2; d<=DOD_MAX_ANG_P; ++d) {
                if (d % 2 == 0) MP[d][i][j] = mul3(MP[d/2][i][j], MP[d/2][i][j]);
                else MP[d][i][j] = mul3(MP[d-1][i][j], acc);
            }
        }
    }

    TM3_5D mvP[DOD_MAX_ANG_P + 1][6];
    for (int j=0; j<6; ++j) {
        TM3_5D acc = neg5(add5(add5(mul_2d_3d(uh[0], RM[j][0]), mul_2d_3d(uh[1], RM[j][1])), mul_2d_3d(uh[2], RM[j][2])));
        mvP[1][j] = acc;
        mvP[2][j] = sqr5(acc);
        for (int q=3; q<=DOD_MAX_ANG_P; ++q) {
            if (q % 2 == 0) mvP[q][j] = sqr5(mvP[q/2][j]);
            else mvP[q][j] = mul5(mvP[q-1][j], acc);
        }
    }
    TM3_5D i6v;
    for (int j=0; j<6; ++j) i6v = add5(i6v, mvP[6][j]);
#if DOD_MAX_ANG_P >= 10
    TM3_5D i10v;
    for (int j=0; j<6; ++j) i10v = add5(i10v, mvP[10][j]);
#endif
#if DOD_MAX_ANG_P >= 12
    TM3_5D i12v;
    for (int j=0; j<6; ++j) i12v = add5(i12v, mvP[12][j]);
#endif

    RadCtx rctx(mid[5], hw[5], tau_mode);
    TM3_6D P;
    P.add_rad1d(rctx.eval_e(0, C_RAD));
    P.add_ang5_rad1(add5(promote2to5(i6u2), i6v), rctx.eval_e(1, C_AI6));
    P.add_ang5_rad1(mul_2d_5d(i6u2, i6v), rctx.eval_e(2, C_P66));
#if DOD_MAX_ANG_P >= 10
    P.add_ang5_rad1(add5(promote2to5(i10u2), i10v), rctx.eval_e(3, C_BI10));
    P.add_ang5_rad1(add5(mul_2d_5d(i6u2, i10v), mul_2d_5d(i10u2, i6v)), rctx.eval_e(4, C_P610));
    P.add_ang5_rad1(mul_2d_5d(i10u2, i10v), rctx.eval_e(5, C_P1010));
#endif
#if DOD_MAX_ANG_P >= 12
    P.add_ang5_rad1(add5(promote2to5(i12u2), i12v), rctx.eval_e(6, C_CI12));
    P.add_ang5_rad1(add5(mul_2d_5d(i6u2, i12v), mul_2d_5d(i12u2, i6v)), rctx.eval_e(7, C_P612));
    P.add_ang5_rad1(add5(mul_2d_5d(i10u2, i12v), mul_2d_5d(i12u2, i10v)), rctx.eval_e(8, C_P1012));
    P.add_ang5_rad1(mul_2d_5d(i12u2, i12v), rctx.eval_e(9, C_P1212));
#endif

    // Cache M_cache[p][d][j] = sum_{i=0..5} muP[p][i] * MP[d][i][j] with exact cross-i d4 cancellation!
    bool has_M[DOD_MAX_ANG_P + 1][DOD_MAX_ANG_P + 1] = {};
    static thread_local TM3_5D M_cache[DOD_MAX_ANG_P + 1][DOD_MAX_ANG_P + 1][6];
    static thread_local double M_cache_d4[DOD_MAX_ANG_P + 1][DOD_MAX_ANG_P + 1][6][70];
    auto get_M = [&](int p, int d, int j) -> const TM3_5D& {
        if (!has_M[p][d]) {
            for (int jj=0; jj<6; ++jj) {
                TM3_5D acc;
                double d4[70] = {};
                for (int ii=0; ii<6; ++ii) acc_mul_2d_3d_d4(acc, d4, muP[p][ii], MP[d][ii][jj], 1.0);
                // Store exact un-folded d4[70] so W0[q][j] cancels across (p,d) BEFORE folding!
                std::memcpy(M_cache_d4[p][d][jj], d4, sizeof(d4));
                M_cache[p][d][jj] = acc;
            }
            has_M[p][d] = true;
        }
        return M_cache[p][d][j];
    };

    auto compute_S = [&](int p, int q, int d) -> TM3_5D {
        if (p == 0 && q == 0) {
            TM3_3D acc; for(int i=0;i<6;++i) for(int j=0;j<6;++j) acc = add3(acc, MP[d][i][j]);
            return promote3to5(acc);
        }
        if (p == 0) {
            TM3_5D acc;
            for (int j=0; j<6; ++j) {
                TM3_3D col; for(int i=0;i<6;++i) col = add3(col, MP[d][i][j]);
                acc = add5(acc, mul_3d_5d(col, mvP[q][j]));
            }
            return acc;
        }
        if (q == 0) {
            TM3_5D acc;
            for (int i=0; i<6; ++i) {
                TM3_3D row; for(int j=0;j<6;++j) row = add3(row, MP[d][i][j]);
                acc = add5(acc, mul_2d_3d(muP[p][i], row));
            }
            return acc;
        }
        TM3_5D acc;
        for (int j=0; j<6; ++j) acc = add5(acc, mul5(get_M(p, d, j), mvP[q][j]));
        return acc;
    };

    // Distributive q-grouped contraction for ALL p>0 && q>0 Stein groups:
    // Cuts 378 full mul5 calls -> 66 mul5 + 66 mul5_nod4 + 66 mul5_deg2 + 66 mul5_deg1
    // AND cancels radial coefficients across (p,d) BEFORE mul5's degree-4/5/6 remainder!
    bool has_q[DOD_MAX_ANG_P + 1] = {};
    static thread_local TM3_5D W0[DOD_MAX_ANG_P + 1][6], W1[DOD_MAX_ANG_P + 1][6];
    static thread_local double W0_l1[DOD_MAX_ANG_P + 1][6], W1_l1[DOD_MAX_ANG_P + 1][6];
    static thread_local double W0_d4[DOD_MAX_ANG_P + 1][6][70];
    static thread_local TM2_5D W2[DOD_MAX_ANG_P + 1][6];
    static thread_local TM1_5D W3[DOD_MAX_ANG_P + 1][6];
    auto tm5_abs = [](const TM3_5D& t) -> double {
        return add_up(add_up(std::fabs(t.c0), add_up(t.b1(), add_up(t.b2(), t.b3()))), t.rmag());
    };
    double mv_abs[DOD_MAX_ANG_P + 1][6];
    for (int q=1; q<=DOD_MAX_ANG_P; ++q) {
        for (int j=0; j<6; ++j) mv_abs[q][j] = tm5_abs(mvP[q][j]);
    }
    auto ensure_q = [&](int q) {
        if (!has_q[q]) {
            for (int j=0; j<6; ++j) {
                W0[q][j] = TM3_5D(); W1[q][j] = TM3_5D();
                W0_l1[q][j] = 0.0; W1_l1[q][j] = 0.0;
                std::memset(W0_d4[q][j], 0, sizeof(W0_d4[q][j]));
                W2[q][j] = TM2_5D(); W3[q][j] = TM1_5D();
            }
            has_q[q] = true;
        }
    };
    double rad_rem_acc = 0.0;

    for (int g=0; g<N_STEIN_GROUPS; ++g) {
        const SteinGroup& G = STEIN_GROUPS[g];
        TM3_1D rg = rctx.eval_s(g, G);
        if (G.p == 0 || G.q == 0) {
            TM3_5D S = compute_S(G.p, G.q, G.d);
            if (G.is_pair) S = add5(S, compute_S(G.q, G.p, G.d));
            P.add_ang5_rad1(S, rg);
            continue;
        }
        auto add_dir = [&](int p, int q, int d) {
            ensure_q(q);
            double s_abs_b = 0.0;
            for (int j=0; j<6; ++j) {
                const TM3_5D& Mj = get_M(p, d, j);
                const double* md4 = M_cache_d4[p][d][j];
                double d4_l1 = 0.0;
                for (int id=0; id<70; ++id) {
                    W0_d4[q][j][id] += rg.c0 * md4[id];
                    d4_l1 = add_up(d4_l1, std::fabs(md4[id]));
                }
                acc_scaled5_d(W0[q][j], W0_l1[q][j], Mj, rg.c0);
                double d4_re0 = mul_up(2.0e-14, mul_up(std::fabs(rg.c0), d4_l1));
                W0[q][j].rlo = sub_dn(W0[q][j].rlo, d4_re0); W0[q][j].rhi = add_up(W0[q][j].rhi, d4_re0);
                // For W1, W2, W3, bound M_cache_d4 soundly into their remainders:
                acc_scaled5_d(W1[q][j], W1_l1[q][j], Mj, rg.c1);
                double r1_d4 = mul_up(std::fabs(rg.c1), d4_l1);
                W1[q][j].rlo = sub_dn(W1[q][j].rlo, r1_d4); W1[q][j].rhi = add_up(W1[q][j].rhi, r1_d4);
                acc_scaled2_d(W2[q][j], Mj, rg.c2);
                double r2_d4 = mul_up(std::fabs(rg.c2), d4_l1);
                W2[q][j].rlo = sub_dn(W2[q][j].rlo, r2_d4); W2[q][j].rhi = add_up(W2[q][j].rhi, r2_d4);
                acc_scaled1_d(W3[q][j], Mj, rg.c3);
                double r3_d4 = mul_up(std::fabs(rg.c3), d4_l1);
                W3[q][j].rlo = sub_dn(W3[q][j].rlo, r3_d4); W3[q][j].rhi = add_up(W3[q][j].rhi, r3_d4);
                double ma = add_up(tm5_abs(Mj), d4_l1);
                s_abs_b = add_up(s_abs_b, mul_up(ma, mv_abs[q][j]));
            }
            rad_rem_acc = add_up(rad_rem_acc, mul_up(rg.rmag(), s_abs_b));
        };
        add_dir(G.p, G.q, G.d);
        if (G.is_pair) add_dir(G.q, G.p, G.d);
    }

    TM3_5D A0, A1, A2, A3;
    double A0_d4[70] = {};
    double A0_d4_l1 = 0.0;
    for (int q=1; q<=DOD_MAX_ANG_P; ++q) {
        if (!has_q[q]) continue;
        for (int j=0; j<6; ++j) {
            // Fold cancelled W0_d4[q][j] into W0[q][j] ONCE per (q, j) BEFORE mul5!
            double r4w = fold_d4_5d(W0[q][j], W0_d4[q][j]);
            W0[q][j].rlo = sub_dn(W0[q][j].rlo, r4w); W0[q][j].rhi = add_up(W0[q][j].rhi, r4w);
            // Accumulate mul5(W0[q][j], mvP[q][j]) with GLOBAL A0_d4[70] cancellation!
            const TM3_5D& a = W0[q][j]; const TM3_5D& b = mvP[q][j];
            TM3_5D r;
            r.c0 = a.c0 * b.c0;
            for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
            for(int qq=0;qq<15;++qq) r.c2[qq] = a.c0*b.c2[qq] + a.c2[qq]*b.c0;
            for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int jj=0;jj<5;++jj) r.c2[Q5_IDX[i][jj]] += ai*b.c1[jj]; }
            for(int c=0;c<35;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
            for(int i=0;i<5;++i){
                const int* ciq=C5_IQ[i]; double ai=a.c1[i], bi=b.c1[i];
                for(int qq=0;qq<15;++qq) r.c3[ciq[qq]] += ai*b.c2[qq] + a.c2[qq]*bi;
            }
            for(int i=0;i<5;++i){ const uint8_t* row=D4_5_IC[i]; double ai=a.c1[i], bi=b.c1[i]; for(int c=0;c<35;++c) A0_d4[row[c]] += ai*b.c3[c] + a.c3[c]*bi; }
            for(int q1=0;q1<15;++q1){ const uint8_t* row=D4_5_QQ[q1]; double aq=a.c2[q1]; for(int q2=0;q2<15;++q2) A0_d4[row[q2]] += aq*b.c2[q2]; }
            double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
            A0_d4_l1 = add_up(A0_d4_l1, add_up(mul_up(a1,b3), add_up(mul_up(a3,b1), mul_up(a2,b2))));
            double hi_56 = add_up(mul_up(a2,b3), add_up(mul_up(a3,b2), mul_up(a3,b3)));
            double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
            double re=add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
            double rem=add_up(add_up(hi_56,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
            r.rlo=-rem; r.rhi=rem;
            A0 = add5(A0, r);
            A1 = add5(A1, mul5_nod4(W1[q][j], mvP[q][j]));
            A2 = add5(A2, mul5_deg2(W2[q][j], mvP[q][j]));
            A3 = add5(A3, mul5_deg1(W3[q][j], mvP[q][j]));
        }
    }
    double r4_A0 = add_up(fold_d4_5d(A0, A0_d4), mul_up(3.0e-13, A0_d4_l1));
    A0.rlo = sub_dn(A0.rlo, r4_A0); A0.rhi = add_up(A0.rhi, r4_A0);
    TM3_1D g0; g0.c0 = 1.0;
    TM3_1D g1; g1.c1 = 1.0;
    TM3_1D g2; g2.c2 = 1.0;
    TM3_1D g3; g3.c3 = 1.0;
    P.add_ang5_rad1(A0, g0);
    P.add_ang5_rad1(A1, g1);
    P.add_ang5_rad1(A2, g2);
    P.add_ang5_rad1(A3, g3);
    P.rlo = sub_dn(P.rlo, rad_rem_acc);
    P.rhi = add_up(P.rhi, rad_rem_acc);
    return P;
}

// ===========================================================================
// 6. Fast Midpoint-Screened Symmetric Affine+Rotational TM1 Overlap Witness for D
// ===========================================================================
struct TM1 {
    double c0, c1[6], rlo, rhi;
    TM1() : c0(0), rlo(0), rhi(0) { for(int i=0;i<6;++i) c1[i]=0; }
    static TM1 con(double v) { TM1 r; r.c0=v; return r; }
    static TM1 var(double m, double h, int idx) { TM1 r; r.c0=m; r.c1[idx]=h; return r; }
    inline double b1() const { double s=0; for(int i=0;i<6;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo), std::fabs(rhi)); }
    inline Iv range() const { double p=b1(); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
    inline double upper() const { return add_up(add_up(c0,rhi), b1()); }
    inline double abs_upper() const {
        double p = b1();
        double hi = add_up(add_up(c0, rhi), p);
        double lo = sub_dn(add_dn(c0, rlo), p);
        return std::max(std::fabs(hi), std::fabs(lo));
    }
};
static TM1 tm1_add(const TM1& a, const TM1& b) {
    TM1 r; double re=0; fold_coeff(add_dn(a.c0,b.c0), add_up(a.c0,b.c0), r.c0, re);
    for(int i=0;i<6;++i) fold_coeff(add_dn(a.c1[i],b.c1[i]), add_up(a.c1[i],b.c1[i]), r.c1[i], re);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static TM1 tm1_sub(const TM1& a, const TM1& b) {
    TM1 nb=b; nb.c0=-b.c0; for(int i=0;i<6;++i)nb.c1[i]=-b.c1[i]; nb.rlo=-b.rhi; nb.rhi=-b.rlo; return tm1_add(a,nb);
}
static TM1 tm1_scale(const TM1& a, double s) {
    TM1 r; double re=0; fold_coeff(mul_dn(a.c0,s), mul_up(a.c0,s), r.c0, re);
    for(int i=0;i<6;++i) fold_coeff(mul_dn(a.c1[i],s), mul_up(a.c1[i],s), r.c1[i], re);
    Iv rr=iv_mul(Iv(a.rlo,a.rhi),Iv(s)); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static TM1 tm1_scale_iv(const TM1& a, Iv s) {
    TM1 r; double re=0; Iv p=iv_mul(Iv(a.c0),s); fold_coeff(p.lo,p.hi,r.c0,re);
    for(int i=0;i<6;++i){ p=iv_mul(Iv(a.c1[i]),s); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    Iv rr=iv_mul(Iv(a.rlo,a.rhi),s); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static TM1 tm1_mul(const TM1& a, const TM1& b) {
    TM1 r; double re=0; fold_coeff(mul_dn(a.c0,b.c0), mul_up(a.c0,b.c0), r.c0, re);
    for(int i=0;i<6;++i) fold_coeff(add_dn(mul_dn(a.c0,b.c1[i]),mul_dn(a.c1[i],b.c0)), add_up(mul_up(a.c0,b.c1[i]),mul_up(a.c1[i],b.c0)), r.c1[i], re);
    double a1=a.b1(),b1=b.b1(),at=add_up(std::fabs(a.c0),a1),bt=add_up(std::fabs(b.c0),b1);
    double rem=add_up(add_up(mul_up(a1,b1),re), add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM1 tm1_inv(const TM1& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inverse hull"); double x0=x.c0; TM1 dx=x; dx.c0=0;
    Iv f0=iv_div_pos(Iv(1),Iv(x0)), f1=iv_neg(iv_div_pos(Iv(1),iv_sqr(Iv(x0))));
    Iv rem2=iv_mul(iv_div_pos(Iv(1),iv_mul(iv_sqr(Ivx),Ivx)), iv_sqr(dx.range()));
    TM1 r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re);
    for(int i=0;i<6;++i){ Iv p=iv_mul(Iv(dx.c1[i]),f1); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    Iv rr=iv_mul(Iv(dx.rlo,dx.rhi),f1); r.rlo=add_dn(sub_dn(rr.lo,re),rem2.lo); r.rhi=add_up(add_up(rr.hi,re),rem2.hi); return r;
}
static TM1 tm1_inv_sqrt(const TM1& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inverse hull"); double x0=x.c0; TM1 dx=x; dx.c0=0;
    Iv s0=iv_sqrt(Iv(x0)), f0=iv_div_pos(Iv(1),s0), f1=iv_neg(iv_div_pos(Iv(0.5),iv_mul(Iv(x0),s0)));
    Iv rem2=iv_mul(iv_div_pos(Iv(0.375),iv_mul(iv_sqr(Ivx),iv_sqrt(Ivx))), iv_sqr(dx.range()));
    TM1 r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re);
    for(int i=0;i<6;++i){ Iv p=iv_mul(Iv(dx.c1[i]),f1); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    Iv rr=iv_mul(Iv(dx.rlo,dx.rhi),f1); r.rlo=add_dn(sub_dn(rr.lo,re),rem2.lo); r.rhi=add_up(add_up(rr.hi,re),rem2.hi); return r;
}

static double M6_MID[6][3];
static void init_m6_mid() {
    for (int k=0; k<6; ++k) for (int c=0; c<3; ++c) M6_MID[k][c] = 0.5 * (M6_IV[k][c].lo + M6_IV[k][c].hi);
}

// Heuristic midpoint witness finder for Dodecahedron D = {y : |M6_MID[k] . y| <= 1}
// Strictly heuristic seed ONLY; 100% soundness is proved by the subsequent FE_UPWARD TM1 check!
static void find_dod_midpoint_witness(const double xm[3], const double Rm[3][3], double ym[3], double& best_s) {
    double r2 = xm[0]*xm[0] + xm[1]*xm[1] + xm[2]*xm[2];
    double r_out_lim = 2.52 * (1.0 + DOD_EPS_CERT_HI);
    if (r2 >= r_out_lim * r_out_lim) { best_s = 10.0; ym[0]=ym[1]=ym[2]=0; return; }

    // 24 half-space constraints: +-m_k . y <= s and +- (R m_k) . (y - x) <= s
    double A[24][3], B[24];
    for (int k = 0; k < 6; ++k) {
        A[2*k][0]   =  M6_MID[k][0]; A[2*k][1]   =  M6_MID[k][1]; A[2*k][2]   =  M6_MID[k][2]; B[2*k]   = 0.0;
        A[2*k+1][0] = -M6_MID[k][0]; A[2*k+1][1] = -M6_MID[k][1]; A[2*k+1][2] = -M6_MID[k][2]; B[2*k+1] = 0.0;
        double rm0 = Rm[0][0]*M6_MID[k][0] + Rm[0][1]*M6_MID[k][1] + Rm[0][2]*M6_MID[k][2];
        double rm1 = Rm[1][0]*M6_MID[k][0] + Rm[1][1]*M6_MID[k][1] + Rm[1][2]*M6_MID[k][2];
        double rm2 = Rm[2][0]*M6_MID[k][0] + Rm[2][1]*M6_MID[k][1] + Rm[2][2]*M6_MID[k][2];
        double bx = rm0*xm[0] + rm1*xm[1] + rm2*xm[2];
        A[12+2*k][0]   =  rm0; A[12+2*k][1]   =  rm1; A[12+2*k][2]   =  rm2; B[12+2*k]   =  bx;
        A[12+2*k+1][0] = -rm0; A[12+2*k+1][1] = -rm1; A[12+2*k+1][2] = -rm2; B[12+2*k+1] = -bx;
    }
    auto eval_max = [&](const double y[3]) {
        double mx = -1e300;
        for (int k = 0; k < 24; ++k) {
            double v = A[k][0]*y[0] + A[k][1]*y[1] + A[k][2]*y[2] - B[k];
            if (v > mx) mx = v;
        }
        return mx;
    };

    ym[0] = 0.5*xm[0]; ym[1] = 0.5*xm[1]; ym[2] = 0.5*xm[2];
    best_s = eval_max(ym);
    double lim_fast = 1.0 + DOD_EPS_CERT_LO;
    if (best_s < lim_fast - 0.08) return;

    double seeds[3][3] = {
        {0.5*xm[0], 0.5*xm[1], 0.5*xm[2]},
        {0.75*xm[0], 0.75*xm[1], 0.75*xm[2]},
        {0.25*xm[0], 0.25*xm[1], 0.25*xm[2]}
    };
    double y[3] = {ym[0], ym[1], ym[2]};
    for (int si = 1; si < 3; ++si) {
        double sv = eval_max(seeds[si]);
        if (sv < best_s) { best_s = sv; ym[0]=y[0]=seeds[si][0]; ym[1]=y[1]=seeds[si][1]; ym[2]=y[2]=seeds[si][2]; }
    }

    const double betas[4] = {15.0, 100.0, 800.0, 6000.0};
    for (int bi = 0; bi < 4; ++bi) {
        double beta = betas[bi];
        for (int it = 0; it < 7; ++it) {
            double vals[24], mx = -1e300;
            for (int k = 0; k < 24; ++k) {
                vals[k] = A[k][0]*y[0] + A[k][1]*y[1] + A[k][2]*y[2] - B[k];
                if (vals[k] > mx) mx = vals[k];
            }
            if (mx < best_s) { best_s = mx; ym[0]=y[0]; ym[1]=y[1]; ym[2]=y[2]; }
            double w[24], wsum = 0.0;
            for (int k = 0; k < 24; ++k) {
                double e = beta * (vals[k] - mx);
                w[k] = (e > -50.0) ? std::exp(e) : 0.0;
                wsum += w[k];
            }
            double g[3] = {0,0,0}, lam = 0.5;
            double H[3][3] = {{lam,0,0},{0,lam,0},{0,0,lam}};
            for (int k = 0; k < 24; ++k) {
                double pk = w[k] / wsum;
                g[0] += pk*A[k][0]; g[1] += pk*A[k][1]; g[2] += pk*A[k][2];
            }
            for (int k = 0; k < 24; ++k) {
                double pk = w[k] / wsum;
                if (pk <= 0.0) continue;
                double e0=A[k][0]-g[0], e1=A[k][1]-g[1], e2=A[k][2]-g[2], bp=beta*pk;
                H[0][0]+=bp*e0*e0; H[0][1]+=bp*e0*e1; H[0][2]+=bp*e0*e2;
                H[1][1]+=bp*e1*e1; H[1][2]+=bp*e1*e2; H[2][2]+=bp*e2*e2;
            }
            H[1][0]=H[0][1]; H[2][0]=H[0][2]; H[2][1]=H[1][2];
            double det = H[0][0]*(H[1][1]*H[2][2]-H[1][2]*H[2][1])
                       - H[0][1]*(H[1][0]*H[2][2]-H[1][2]*H[2][0])
                       + H[0][2]*(H[1][0]*H[2][1]-H[1][1]*H[2][0]);
            if (std::fabs(det) < 1e-18) break;
            double invd = 1.0 / det;
            double dy[3] = {
                -invd*((H[1][1]*H[2][2]-H[1][2]*H[2][1])*g[0] + (H[0][2]*H[2][1]-H[0][1]*H[2][2])*g[1] + (H[0][1]*H[1][2]-H[0][2]*H[1][1])*g[2]),
                -invd*((H[1][2]*H[2][0]-H[1][0]*H[2][2])*g[0] + (H[0][0]*H[2][2]-H[0][2]*H[2][0])*g[1] + (H[0][2]*H[1][0]-H[0][0]*H[1][2])*g[2]),
                -invd*((H[1][0]*H[2][1]-H[1][1]*H[2][0])*g[0] + (H[0][1]*H[2][0]-H[0][0]*H[2][1])*g[1] + (H[0][0]*H[1][1]-H[0][1]*H[1][0])*g[2])
            };
            double step = 1.0, cur_f = mx; bool moved = false;
            for (int ls = 0; ls < 14; ++ls) {
                double ny[3] = {y[0]+step*dy[0], y[1]+step*dy[1], y[2]+step*dy[2]};
                double nf = eval_max(ny);
                if (nf < cur_f - 1e-14) { y[0]=ny[0]; y[1]=ny[1]; y[2]=ny[2]; moved=true; if(nf<best_s){best_s=nf; ym[0]=ny[0];ym[1]=ny[1];ym[2]=ny[2];} break; }
                step *= 0.5;
            }
            if (!moved || dy[0]*dy[0]+dy[1]*dy[1]+dy[2]*dy[2] < 1e-16) break;
        }
    }
    y[0]=ym[0]; y[1]=ym[1]; y[2]=ym[2];
    double alpha_sg = 0.06;
    for (int it = 0; it < 16; ++it) {
        int bk = 0; double mx = -1e300;
        for (int k = 0; k < 24; ++k) {
            double v = A[k][0]*y[0] + A[k][1]*y[1] + A[k][2]*y[2] - B[k];
            if (v > mx) { mx = v; bk = k; }
        }
        if (mx < best_s) { best_s = mx; ym[0]=y[0]; ym[1]=y[1]; ym[2]=y[2]; }
        y[0] -= alpha_sg * A[bk][0]; y[1] -= alpha_sg * A[bk][1]; y[2] -= alpha_sg * A[bk][2];
        alpha_sg *= 0.85;
    }
}

static bool box_wholly_inside_overlap(const Box6& B, int& ov_split_dim, bool& mid_overlaps) {
    ov_split_dim = -1; mid_overlaps = false;
    double mid[6], hw[6];
    for (int d=0;d<6;++d) { mid[d]=0.5*(B.lo[d]+B.hi[d]); hw[d]=std::max(sub_up(B.hi[d],mid[d]), sub_up(mid[d],B.lo[d])); }
    double a_m=mid[0], b_m=mid[1], t1m=mid[2], t2m=mid[3], t3m=mid[4], r_m=mid[5];
    double invn = 1.0/std::sqrt(1.0 + a_m*a_m + b_m*b_m);
    double xm[3] = { r_m*a_m*invn, r_m*b_m*invn, r_m*invn };
    double den = 1.0 + t1m*t1m + t2m*t2m + t3m*t3m;
    double Rm[3][3] = {
        {(1+t1m*t1m-t2m*t2m-t3m*t3m)/den, 2*(t1m*t2m-t3m)/den, 2*(t1m*t3m+t2m)/den},
        {2*(t1m*t2m+t3m)/den, (1-t1m*t1m+t2m*t2m-t3m*t3m)/den, 2*(t2m*t3m-t1m)/den},
        {2*(t1m*t3m-t2m)/den, 2*(t2m*t3m+t1m)/den, (1-t1m*t1m-t2m*t2m+t3m*t3m)/den}
    };
    double ym[3], best_s = 10.0;
    find_dod_midpoint_witness(xm, Rm, ym, best_s);
    double lim = add_dn(1.0, DOD_EPS_CERT_LO);
    if (best_s >= lim) return false;
    mid_overlaps = true;

    double zm[3];
    for(int j=0;j<3;++j) zm[j]=Rm[0][j]*(ym[0]-xm[0])+Rm[1][j]*(ym[1]-xm[1])+Rm[2][j]*(ym[2]-xm[2]);
    TM1 a=TM1::var(mid[0],hw[0],0), b=TM1::var(mid[1],hw[1],1), r=TM1::var(mid[5],hw[5],5);
    TM1 ni=tm1_inv_sqrt(tm1_add(TM1::con(1), tm1_add(tm1_mul(a,a), tm1_mul(b,b))));
    TM1 x[3]={tm1_mul(r,tm1_mul(a,ni)), tm1_mul(r,tm1_mul(b,ni)), tm1_mul(r,ni)};
    TM1 t1=TM1::var(mid[2],hw[2],2), t2=TM1::var(mid[3],hw[3],3), t3=TM1::var(mid[4],hw[4],4);
    TM1 t1s=tm1_mul(t1,t1), t2s=tm1_mul(t2,t2), t3s=tm1_mul(t3,t3);
    TM1 iden=tm1_inv(tm1_add(TM1::con(1), tm1_add(t1s, tm1_add(t2s, t3s))));
    TM1 t12=tm1_mul(t1,t2), t13=tm1_mul(t1,t3), t23=tm1_mul(t2,t3);
    TM1 R[3][3]={
        {tm1_mul(tm1_sub(tm1_add(TM1::con(1),t1s),tm1_add(t2s,t3s)),iden), tm1_mul(tm1_scale(tm1_sub(t12,t3),2.0),iden), tm1_mul(tm1_scale(tm1_add(t13,t2),2.0),iden)},
        {tm1_mul(tm1_scale(tm1_add(t12,t3),2.0),iden), tm1_mul(tm1_sub(tm1_add(TM1::con(1),t2s),tm1_add(t1s,t3s)),iden), tm1_mul(tm1_scale(tm1_sub(t23,t1),2.0),iden)},
        {tm1_mul(tm1_scale(tm1_sub(t13,t2),2.0),iden), tm1_mul(tm1_scale(tm1_add(t23,t1),2.0),iden), tm1_mul(tm1_sub(tm1_add(TM1::con(1),t3s),tm1_add(t1s,t2s)),iden)}
    };
    auto test_y_tm1 = [&](const TM1 y_in[3], int& out_split_dim) -> bool {
        TM1 ymx[3];
        for (int i = 0; i < 3; ++i) ymx[i] = tm1_sub(y_in[i], x[i]);
        auto pick_dim = [&](const TM1& acc) {
            int bd = 0; double bv = -1.0;
            if (acc.rmag() > 0.5 * acc.b1()) {
                for (int d=0; d<6; ++d) { double v = hw[d]*(d==5?1.0:(d>=2?2.0:1.2)); if (v > bv) { bv=v; bd=d; } }
            } else {
                for (int d=0; d<6; ++d) { double v = std::fabs(acc.c1[d]); if (v > bv) { bv=v; bd=d; } }
            }
            out_split_dim = bd;
        };
        // 100% SOUND FE_UPWARD check: |M6_IV[k] . y(B)| < lim for all k = 0..5!
        for (int k=0; k<6; ++k) {
            TM1 acc;
            for (int c=0; c<3; ++c) {
                if (M6_IV[k][c].lo != 0.0 || M6_IV[k][c].hi != 0.0)
                    acc = tm1_add(acc, tm1_scale_iv(y_in[c], Iv(M6_IV[k][c])));
            }
            if (!(acc.abs_upper() < lim)) { pick_dim(acc); return false; }
        }
        // 100% SOUND FE_UPWARD check: |M6_IV[k] . (R^T (y - x))| < lim for all k = 0..5!
        TM1 w[3];
        for(int j=0;j<3;++j) w[j]=tm1_add(tm1_mul(R[0][j],ymx[0]), tm1_add(tm1_mul(R[1][j],ymx[1]), tm1_mul(R[2][j],ymx[2])));
        for (int k=0; k<6; ++k) {
            TM1 acc;
            for (int c=0; c<3; ++c) {
                if (M6_IV[k][c].lo != 0.0 || M6_IV[k][c].hi != 0.0)
                    acc = tm1_add(acc, tm1_scale_iv(w[c], Iv(M6_IV[k][c])));
            }
            if (!(acc.abs_upper() < lim)) { pick_dim(acc); return false; }
        }
        return true;
    };

    // Pass 1: Fast symmetric midpoint witness y = ym + 0.5*(dx + dRz)
    TM1 y[3];
    for(int i=0;i<3;++i){
        TM1 dx=tm1_sub(x[i],TM1::con(xm[i]));
        TM1 dRz=tm1_add(tm1_scale(tm1_sub(R[i][0],TM1::con(Rm[i][0])),zm[0]),
                tm1_add(tm1_scale(tm1_sub(R[i][1],TM1::con(Rm[i][1])),zm[1]), tm1_scale(tm1_sub(R[i][2],TM1::con(Rm[i][2])),zm[2])));
        y[i]=tm1_add(TM1::con(ym[i]), tm1_scale(tm1_add(dx,dRz),0.5));
    }
    if (test_y_tm1(y, ov_split_dim)) return true;

    // Pass 2 (100% SOUND active-face affine Chebyshev witness for sharp edge-edge/vertex-edge contacts!):
    // Solve softmax-weighted 4x4 linear system for optimal affine sensitivity C[3][6] so O(h) drift vanishes!
    double A24[24][3], B24[24], vals[24], mxv = -1e300;
    for (int k = 0; k < 6; ++k) {
        double m0 = M6_MID[k][0], m1 = M6_MID[k][1], m2 = M6_MID[k][2];
        A24[k][0] = m0; A24[k][1] = m1; A24[k][2] = m2; B24[k] = 0.0;
        A24[6+k][0] = -m0; A24[6+k][1] = -m1; A24[6+k][2] = -m2; B24[6+k] = 0.0;
        double n0 = Rm[0][0]*m0 + Rm[0][1]*m1 + Rm[0][2]*m2;
        double n1 = Rm[1][0]*m0 + Rm[1][1]*m1 + Rm[1][2]*m2;
        double n2 = Rm[2][0]*m0 + Rm[2][1]*m1 + Rm[2][2]*m2;
        double bx = n0*xm[0] + n1*xm[1] + n2*xm[2];
        A24[12+k][0] = n0; A24[12+k][1] = n1; A24[12+k][2] = n2; B24[12+k] = bx;
        A24[18+k][0] = -n0; A24[18+k][1] = -n1; A24[18+k][2] = -n2; B24[18+k] = -bx;
    }
    for (int k = 0; k < 24; ++k) {
        vals[k] = A24[k][0]*ym[0] + A24[k][1]*ym[1] + A24[k][2]*ym[2] - B24[k];
        if (vals[k] > mxv) mxv = vals[k];
    }
    double wk[24], wsum = 0.0;
    const double beta_aff = 2500.0;
    for (int k = 0; k < 24; ++k) {
        double e = beta_aff * (vals[k] - mxv);
        wk[k] = (e > -40.0) ? std::exp(e) : 0.0;
        wsum += wk[k];
    }
    if (wsum > 0.0) {
        for (int k = 0; k < 24; ++k) wk[k] /= wsum;
        // Build 4x4 normal matrix G for unknowns (C0, C1, C2, s): minimize sum_k wk*(A_k.C - s + rhs_k)^2 + reg*||C - C_old||^2
        const double reg = 1e-5;
        double G[4][4] = {{reg,0,0,0},{0,reg,0,0},{0,0,reg,0},{0,0,0,1e-9}};
        for (int k = 0; k < 24; ++k) {
            if (wk[k] <= 0.0) continue;
            double v4[4] = {A24[k][0], A24[k][1], A24[k][2], -1.0};
            for (int r = 0; r < 4; ++r)
                for (int c = 0; c < 4; ++c)
                    G[r][c] += wk[k] * v4[r] * v4[c];
        }
        // Build 6 RHS vectors simultaneously for d = 0..5
        double ymx_m[3] = {ym[0] - xm[0], ym[1] - xm[1], ym[2] - xm[2]};
        double M_aug[4][10];
        for (int r = 0; r < 4; ++r) {
            for (int c = 0; c < 4; ++c) M_aug[r][c] = G[r][c];
            for (int d = 0; d < 6; ++d) M_aug[r][4 + d] = (r < 3) ? (reg * y[r].c1[d]) : 0.0;
        }
        for (int k = 12; k < 24; ++k) {
            if (wk[k] <= 0.0) continue;
            int j = (k < 18) ? (k - 12) : (k - 18);
            double sgn = (k < 18) ? 1.0 : -1.0;
            double v4[4] = {A24[k][0], A24[k][1], A24[k][2], -1.0};
            for (int d = 0; d < 6; ++d) {
                // rhs_{k,d} = sgn * m_j . (dR_d^T (ym - xm)) - A24[k] . dx_d
                double dRTy[3];
                for (int q = 0; q < 3; ++q)
                    dRTy[q] = R[0][q].c1[d]*ymx_m[0] + R[1][q].c1[d]*ymx_m[1] + R[2][q].c1[d]*ymx_m[2];
                double r_kd = sgn * (M6_MID[j][0]*dRTy[0] + M6_MID[j][1]*dRTy[1] + M6_MID[j][2]*dRTy[2])
                            - (A24[k][0]*x[0].c1[d] + A24[k][1]*x[1].c1[d] + A24[k][2]*x[2].c1[d]);
                for (int r = 0; r < 4; ++r) M_aug[r][4 + d] -= wk[k] * v4[r] * r_kd;
            }
        }
        // Gaussian elimination with partial pivoting on 4x4 system
        bool ok4 = true;
        for (int col = 0; col < 4; ++col) {
            int piv = col;
            for (int r = col + 1; r < 4; ++r)
                if (std::fabs(M_aug[r][col]) > std::fabs(M_aug[piv][col])) piv = r;
            if (std::fabs(M_aug[piv][col]) < 1e-14) { ok4 = false; break; }
            if (piv != col) for (int c = col; c < 10; ++c) std::swap(M_aug[col][c], M_aug[piv][c]);
            double invp = 1.0 / M_aug[col][col];
            for (int c = col; c < 10; ++c) M_aug[col][c] *= invp;
            for (int r = 0; r < 4; ++r) {
                if (r == col) continue;
                double f = M_aug[r][col];
                for (int c = col; c < 10; ++c) M_aug[r][c] -= f * M_aug[col][c];
            }
        }
        if (ok4) {
            TM1 y_aff[3];
            for (int i = 0; i < 3; ++i) {
                y_aff[i] = TM1::con(ym[i]);
                for (int d = 0; d < 6; ++d) y_aff[i].c1[d] = M_aug[i][4 + d];
            }
            int aff_split = -1;
            if (test_y_tm1(y_aff, aff_split)) return true;
            if (aff_split >= 0) ov_split_dim = aff_split;
        }
    }
    return false;
}

// ===========================================================================
// 7. Point Evaluator & 2,000-Point Startup Soundness Audit (Finite + TAIL_TAU!)
// ===========================================================================
static double eval_P_point(double a, double b, double t1, double t2, double t3, double x5, bool tau_mode) {
    double invn = 1.0/std::sqrt(1.0 + a*a + b*b);
    double uh[3]={a*invn, b*invn, invn};
    double den=1.0+t1*t1+t2*t2+t3*t3;
    double R[3][3]={
        {(1+t1*t1-t2*t2-t3*t3)/den, 2*(t1*t2-t3)/den, 2*(t1*t3+t2)/den},
        {2*(t1*t2+t3)/den, (1-t1*t1+t2*t2-t3*t3)/den, 2*(t2*t3-t1)/den},
        {2*(t1*t3-t2)/den, 2*(t2*t3+t1)/den, (1-t1*t1-t2*t2+t3*t3)/den}
    };
    double vh[3]; for(int j=0;j<3;++j) vh[j]=-(uh[0]*R[0][j]+uh[1]*R[1][j]+uh[2]*R[2][j]);
    double mu[6], mv[6], M[6][6];
    for(int k=0;k<6;++k){
        mu[k]=M6_MID[k][0]*uh[0]+M6_MID[k][1]*uh[1]+M6_MID[k][2]*uh[2];
        mv[k]=M6_MID[k][0]*vh[0]+M6_MID[k][1]*vh[1]+M6_MID[k][2]*vh[2];
    }
    for(int i=0;i<6;++i) for(int j=0;j<6;++j){
        double rm0=R[0][0]*M6_MID[j][0]+R[0][1]*M6_MID[j][1]+R[0][2]*M6_MID[j][2];
        double rm1=R[1][0]*M6_MID[j][0]+R[1][1]*M6_MID[j][1]+R[1][2]*M6_MID[j][2];
        double rm2=R[2][0]*M6_MID[j][0]+R[2][1]*M6_MID[j][1]+R[2][2]*M6_MID[j][2];
        M[i][j]=M6_MID[i][0]*rm0+M6_MID[i][1]*rm1+M6_MID[i][2]*rm2;
    }
    double i6u=0,i6v=0,i10u=0,i10v=0;
#if DOD_MAX_ANG_P >= 12
    double i12u=0,i12v=0;
#endif
    for(int k=0;k<6;++k){
        double u2=mu[k]*mu[k], v2=mv[k]*mv[k];
        double u6=u2*u2*u2, v6=v2*v2*v2;
        i6u+=u6; i6v+=v6; i10u+=u6*u2*u2; i10v+=v6*v2*v2;
#if DOD_MAX_ANG_P >= 12
        i12u+=u6*u6; i12v+=v6*v6;
#endif
    }
    double sa_p[MAX_KT + 1], x2_p[MAX_KT + 1];
    double x2 = x5 * x5;
    sa_p[0] = 1.0; x2_p[0] = 1.0;
    for (int k=1; k<=MAX_KT; ++k) { sa_p[k] = sa_p[k-1] * DOD_SA_SQ; x2_p[k] = x2_p[k-1] * x2; }
    double rad_w[MAX_KT + 1];
    for (int k=0; k<=MAX_KT; ++k) rad_w[k] = sa_p[k] * x2_p[tau_mode ? (MAX_KT - k) : k];
    auto rad = [&](const CertIv* C, int mn, int mx) {
        double acc = 0.0;
        for (int k=mn; k<=mx; ++k) {
            if (C[k].lo==0.0 && C[k].hi==0.0) continue;
            acc += 0.5*(C[k].lo+C[k].hi) * rad_w[k];
        }
        return acc;
    };
    double muP[DOD_MAX_ANG_P + 1][6], mvP[DOD_MAX_ANG_P + 1][6], MP[DOD_MAX_ANG_P + 1][6][6];
    for (int i=0; i<6; ++i) {
        muP[0][i] = 1.0; mvP[0][i] = 1.0;
        for (int p=1; p<=DOD_MAX_ANG_P; ++p) { muP[p][i] = muP[p-1][i] * mu[i]; mvP[p][i] = mvP[p-1][i] * mv[i]; }
        for (int j=0; j<6; ++j) {
            MP[0][i][j] = 1.0;
            for (int d=1; d<=DOD_MAX_ANG_P; ++d) MP[d][i][j] = MP[d-1][i][j] * M[i][j];
        }
    }
    double ps = rad(C_RAD,0,MAX_KT) + (i6u+i6v)*rad(C_AI6,0,MAX_KT) + (i10u+i10v)*rad(C_BI10,0,MAX_KT)
              + (i6u*i6v)*rad(C_P66,0,MAX_KT) + (i6u*i10v+i10u*i6v)*rad(C_P610,0,MAX_KT) + (i10u*i10v)*rad(C_P1010,0,MAX_KT);
#if DOD_MAX_ANG_P >= 12
    ps += (i12u+i12v)*rad(C_CI12,0,MAX_KT) + (i6u*i12v+i12u*i6v)*rad(C_P612,0,MAX_KT)
        + (i10u*i12v+i12u*i10v)*rad(C_P1012,0,MAX_KT) + (i12u*i12v)*rad(C_P1212,0,MAX_KT);
#endif
    for (int g=0; g<N_STEIN_GROUPS; ++g) {
        const SteinGroup& G = STEIN_GROUPS[g];
        double S1=0, S2=0;
        const double (&Mp)[6] = muP[G.p], (&Mq)[6] = mvP[G.q];
        const double (&Mpq)[6] = muP[G.q], (&Mqp)[6] = mvP[G.p];
        const double (&Md)[6][6] = MP[G.d];
        if (!G.is_pair) {
            for(int i=0;i<6;++i){ double ui=Mp[i]; for(int j=0;j<6;++j) S1 += ui * Mq[j] * Md[i][j]; }
        } else {
            for(int i=0;i<6;++i){ double u1=Mp[i], u2=Mpq[i]; for(int j=0;j<6;++j){ double md=Md[i][j]; S1 += u1*Mq[j]*md; S2 += u2*Mqp[j]*md; } }
        }
        ps += (S1 + S2) * rad(G.c, G.min_kt, G.max_kt);
    }
    return ps;
}

static bool run_tm_mutation_guards() {
    // Guard E1: fold_d4_5d soundness on wide pure degree-2 polynomials (product is pure degree 4!).
    // If fold_d4_5d returns 0, the TM3 drops all degree-4 terms and misses exact corner values!
    {
        TM3_5D a, b;
        a.c2[Q5_IDX[0][0]] = 1.0; a.c2[Q5_IDX[1][1]] = 1.0; a.c2[Q5_IDX[2][2]] = 1.0;
        a.c2[Q5_IDX[0][3]] = 0.5; a.c2[Q5_IDX[1][4]] = -0.5;
        b.c2[Q5_IDX[0][0]] = 1.0; b.c2[Q5_IDX[2][2]] = 1.0; b.c2[Q5_IDX[4][4]] = 1.0;
        b.c2[Q5_IDX[0][1]] = 0.5;
        TM3_5D p = mul5(a, b);
        Iv rng = p.range();
        // At x = (1, 1, 1, 1, -1): a = 1+1+1+0.5+0.5 = 4.0, b = 1+1+1+0.5 = 3.5 -> exact = 14.0
        // At x = (1, 0, 0, 0, 0):  a = 1.0, b = 1.0 -> exact = 1.0
        if (!(rng.lo <= 14.0 && 14.0 <= rng.hi && rng.lo <= 1.0 && 1.0 <= rng.hi)) {
            std::fprintf(stderr, "TM GUARD E1 FAIL (mul5/fold_d4_5d): range=[%.6e, %.6e] misses exact 14.0!\n", rng.lo, rng.hi);
            return false;
        }
        TM3_5D s = sqr5(a);
        Iv srng = s.range();
        if (!(srng.lo <= 16.0 && 16.0 <= srng.hi)) {
            std::fprintf(stderr, "TM GUARD E1b FAIL (sqr5/fold_d4_5d): range=[%.6e, %.6e] misses exact 16.0!\n", srng.lo, srng.hi);
            return false;
        }
    }
    // Guard M1: inv_sqrt2 Lagrange 4th-order remainder on wide box x in [0.5, 1.5]
    {
        TM3_2D x = TM3_2D::var(1.0, 0.5, 0);
        TM3_2D y = inv_sqrt2(x);
        Iv yr = y.range();
        double exact_hi = std::sqrt(2.0); // 1/sqrt(0.5) = 1.4142135623730951
        if (!(yr.lo <= exact_hi && exact_hi <= yr.hi)) {
            std::fprintf(stderr, "TM GUARD M1 FAIL (inv_sqrt2 remainder): range=[%.12f, %.12f] misses sqrt(2)!\n", yr.lo, yr.hi);
            return false;
        }
    }
    // Guard M2: mul5 hi_ord truncation remainder on pure cubic product x0^3 * x0^3 = x0^6
    {
        TM3_5D a, b;
        a.c3[C5_IDX[0][0][0]] = 1.0;
        b.c3[C5_IDX[0][0][0]] = 1.0;
        TM3_5D p = mul5(a, b);
        Iv rng = p.range();
        if (!(rng.lo <= 1.0 && 1.0 <= rng.hi)) {
            std::fprintf(stderr, "TM GUARD M2 FAIL (mul5 hi_ord): range=[%.6e, %.6e] misses 1.0!\n", rng.lo, rng.hi);
            return false;
        }
    }
    // Guard M5: TM3_6D::upper_bound and lower_bound include all cubic terms
    {
        TM3_6D t;
        t.c3[0] = 1.0;
        if (!(t.upper_bound() >= 1.0 && t.lower_bound() <= -1.0)) {
            std::fprintf(stderr, "TM GUARD M5 FAIL (TM3_6D cubic bound): [%.6e, %.6e]\n", t.lower_bound(), t.upper_bound());
            return false;
        }
    }
    // Guard REF: Independent exact-Q(sqrt(5)) reference checkpoint at R=I, u=(0,0,1) [a=0,b=0], r=2.3!
    // Exact certified value from cert_102c_m12_60grp_sealed_v4.json: P = -2.622109080338262
    {
        Box6 Bref = {{0.0, 0.0, 0.0, 0.0, 0.0, 2.3}, {1e-4, 1e-4, 1e-4, 1e-4, 1e-4, 2.3001}};
        TM3_6D Pref = eval_P_tm3(Bref, false);
        double ref_val = -2.622109080338262;
        if (!(Pref.lower_bound() <= ref_val && ref_val <= Pref.upper_bound())) {
            std::fprintf(stderr, "TM GUARD REF FAIL: exact Q(sqrt(5)) checkpoint %.12f outside [%.12f, %.12f]!\n",
                         ref_val, Pref.lower_bound(), Pref.upper_bound());
            return false;
        }
    }
    return true;
}

static bool run_soundness_audit_all() {
    if (!run_tm_mutation_guards()) return false;
    // Deterministic portable xorshift64* (eliminates libc rand() variance)
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    auto urand = [&](double lo, double hi) {
        rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
        double u = (double)((rng * 2685821657736338717ULL) >> 11) * 0x1.0p-53;
        return lo + (hi - lo) * u;
    };
    int tested_fin = 0, tested_tau = 0;
    for (int b=0; b<40; ++b) {
        bool tm = (b >= 20);
        double w = (b % 2 == 0) ? 0.015 : 0.035;
        Box6 B;
        B.lo[0]=urand(0.0, A_MAX_HI - w); B.hi[0]=B.lo[0]+w;
        double bmax = std::max(0.02, INV_PHI_IV.lo - PHI_IV.hi * B.hi[0]);
        B.lo[1]=urand(0.0, std::max(0.0, bmax - w)); B.hi[1]=std::min(B_MAX_HI, B.lo[1]+w);
        for(int d=2;d<5;++d){ B.lo[d]=urand(-T_I_HI, T_I_HI - w); B.hi[d]=B.lo[d]+w; }
        if (!tm) {
            double r0 = (b < 7) ? urand(2.01, 2.55) : ((b < 14) ? urand(2.55, 3.80) : urand(3.80, 5.50));
            B.lo[5] = r0; B.hi[5] = r0 + w;
        } else {
            B.lo[5] = (b < 26) ? 0.0 : urand(0.0, 0.25);
            B.hi[5] = B.lo[5] + 0.015;
        }
        TM3_6D P = eval_P_tm3(B, tm);
        double lb = P.lower_bound(), ub = P.upper_bound();
        for (int p=0; p<50; ++p) {
            double pt[6]; for(int d=0;d<6;++d) pt[d]=urand(B.lo[d], B.hi[d]);
            double val = eval_P_point(pt[0],pt[1],pt[2],pt[3],pt[4],pt[5], tm);
            double tol = 1e-9 * std::max(1.0, std::fabs(val));
            if (val < lb - tol || val > ub + tol) {
                printf("AUDIT FAIL (box=%d tau=%d): val=%.12e outside [%.12e, %.12e]!\n", b, (int)tm, val, lb, ub);
                return false;
            }
            if (tm) tested_tau++; else tested_fin++;
        }
    }
    printf("SOUNDNESS AUDIT PASS (TM guards E1/M1/M2/M5/REF + %d finite + %d TAIL_TAU = %d randomized 6D points across C_{Ih} x V_I verified inside [lb, ub]!)\n",
           tested_fin, tested_tau, tested_fin + tested_tau);
    std::fflush(stdout);
    return true;
}

static bool verify_bulk_root_grid(const std::vector<Box6>& roots, double d5_lo, double d5_hi) {
    if ((int)roots.size() != 576) {
        std::fprintf(stderr, "BULK ROOT GRID FAIL: expected 576 roots, got %zu\n", roots.size());
        return false;
    }
    for (const Box6& b : roots) {
        for (int d = 0; d < 6; ++d) {
            if (!std::isfinite(b.lo[d]) || !std::isfinite(b.hi[d]) || b.lo[d] > b.hi[d]) return false;
        }
        if (b.lo[5] != d5_lo || b.hi[5] != d5_hi) return false;
    }
    // Check 250 deterministic points spanning C_{Ih} x V_I x [d5_lo, d5_hi]
    uint64_t rng = 0x243f6a8885a308d3ULL;
    auto urand = [&]() { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; return (double)((rng * 2685821657736338717ULL) >> 11) * 0x1.0p-53; };
    const double s5 = std::sqrt(5.0);
    const double phi = 0.5 * (1.0 + s5);
    const double inv_phi = 0.5 * (s5 - 1.0);
    const double inv_phi2 = inv_phi * inv_phi;
    const double tan_pi10 = std::tan(3.14159265358979323846 / 10.0);
    for (int k = 0; k < 250; ++k) {
        double a, b, t[3];
        if (k == 0) { a = 0.0; b = 0.0; t[0]=t[1]=t[2]=0.0; }
        else if (k == 1) { a = inv_phi2; b = 0.0; t[0]=t[1]=t[2]=0.0; }
        else if (k == 2) { a = 0.0; b = inv_phi; t[0]=t[1]=t[2]=0.0; }
        else {
            do { a = urand() * inv_phi2; b = urand() * inv_phi; } while (phi * a + b > inv_phi);
            while (true) {
                t[0] = (2*urand()-1.0)*inv_phi2; t[1] = (2*urand()-1.0)*inv_phi2; t[2] = (2*urand()-1.0)*inv_phi2;
                bool ok = true;
                for (int m=0;m<6;++m) {
                    if (std::fabs(M6_MID[m][0]*t[0] + M6_MID[m][1]*t[1] + M6_MID[m][2]*t[2]) > tan_pi10) { ok = false; break; }
                }
                if (ok) break;
            }
        }
        double d5 = (k == 0) ? d5_lo : ((k == 1) ? d5_hi : (d5_lo + (d5_hi - d5_lo) * urand()));
        bool hit = false;
        for (const Box6& bx : roots) {
            if (bx.lo[0] <= a && a <= bx.hi[0] && bx.lo[1] <= b && b <= bx.hi[1] &&
                bx.lo[2] <= t[0] && t[0] <= bx.hi[2] && bx.lo[3] <= t[1] && t[1] <= bx.hi[3] &&
                bx.lo[4] <= t[2] && t[2] <= bx.hi[4] && bx.lo[5] <= d5 && d5 <= bx.hi[5]) {
                hit = true; break;
            }
        }
        if (!hit) {
            std::fprintf(stderr, "BULK ROOT GRID COVERAGE FAIL at pt #%d!\n", k);
            return false;
        }
    }
    return true;
}

// ===========================================================================
// 8. Branch-and-Bound Driver (Exact 7,200x C_{Ih} x V_I Fundamental Domain!)
// ===========================================================================
static std::atomic<long long> g_visited{0}, g_nodes{0}, g_dom{0}, g_ov{0}, g_neg{0}, g_skip{0}, g_uncert{0};
static std::atomic<int> g_reached_depth{0};
static int g_max_depth = 56;
static long long g_max_nodes = 0;
static bool g_tau_mode = false;
static long long g_uncert_cap = 8;

struct WorkItem { Box6 B; int depth; };
static std::mutex g_ws_mtx;
static std::condition_variable g_ws_cv;
static std::vector<WorkItem> g_ws_stack;
static std::atomic<int> g_ws_idle{0};
static int g_ws_active = 0;
static bool g_ws_done = false;

static inline bool ws_try_offload(const Box6& R, int depth) {
    if (depth > 32 || g_ws_idle.load(std::memory_order_relaxed) <= 0) return false;
    {
        std::lock_guard<std::mutex> lk(g_ws_mtx);
        if (g_ws_stack.size() >= 4096) return false;
        g_ws_stack.push_back({R, depth});
    }
    g_ws_cv.notify_one();
    return true;
}

static inline bool box_outside_fundamental_domain(const Box6& B) {
    // (1) Exact Coxeter chamber C_{Ih}: a >= 0, b >= 0, PHI * a + b <= INV_PHI!
    if (add_dn(mul_dn(PHI_IV.lo, B.lo[0]), B.lo[1]) > INV_PHI_IV.hi) return true;
    // (2) Exact 600-cell Voronoi cell V_I: |M6_IV[k] . t| <= TAN_PI10_IV for all k = 0..5!
    Iv t0(B.lo[2], B.hi[2]), t1(B.lo[3], B.hi[3]), t2(B.lo[4], B.hi[4]);
    for (int k=0; k<6; ++k) {
        Iv dot = iv_add(iv_add(iv_mul(Iv(M6_IV[k][0]), t0), iv_mul(Iv(M6_IV[k][1]), t1)), iv_mul(Iv(M6_IV[k][2]), t2));
        if (dot.lo > TAN_PI10_IV.hi || dot.hi < -TAN_PI10_IV.hi) return true;
    }
    return false;
}

static void certify_box(const Box6& B, int depth) {
    if (g_uncert.load(std::memory_order_relaxed) >= g_uncert_cap) return;
    if (g_max_nodes > 0 && g_nodes.load(std::memory_order_relaxed) >= g_max_nodes) return;
    g_visited.fetch_add(1, std::memory_order_relaxed);
    if (box_outside_fundamental_domain(B)) {
        g_dom.fetch_add(1, std::memory_order_relaxed); return;
    }
    g_nodes.fetch_add(1, std::memory_order_relaxed);
    int prev_d = g_reached_depth.load(std::memory_order_relaxed);
    while (depth > prev_d && !g_reached_depth.compare_exchange_weak(prev_d, depth, std::memory_order_relaxed)) {}

    int ov_split_dim = -1;
    bool mid_overlaps = false;
    // Contact shell max radius is 2 * gamma * (1 + eps) < 2.52 * (1 + eps_hi):
    if (!g_tau_mode && B.lo[5] < mul_up(2.52, add_up(1.0, DOD_EPS_CERT_HI))) {
        if (box_wholly_inside_overlap(B, ov_split_dim, mid_overlaps)) { g_ov.fetch_add(1, std::memory_order_relaxed); return; }
        if (mid_overlaps && ov_split_dim >= 0 && depth < g_max_depth) {
            double m0=0.5*(B.lo[0]+B.hi[0]), m1=0.5*(B.lo[1]+B.hi[1]), m2=0.5*(B.lo[2]+B.hi[2]),
                   m3=0.5*(B.lo[3]+B.hi[3]), m4=0.5*(B.lo[4]+B.hi[4]), m5=0.5*(B.lo[5]+B.hi[5]);
            if (eval_P_point(m0, m1, m2, m3, m4, m5, false) > -1e-6) {
                g_skip.fetch_add(1, std::memory_order_relaxed);
                double m = 0.5*(B.lo[ov_split_dim] + B.hi[ov_split_dim]);
                Box6 L = B, R = B; L.hi[ov_split_dim] = m; R.lo[ov_split_dim] = m;
                if (ws_try_offload(R, depth + 1)) {
                    certify_box(L, depth + 1);
                } else {
                    certify_box(L, depth + 1);
                    certify_box(R, depth + 1);
                }
                return;
            }
        }
    }

    TM3_6D P = eval_P_tm3(B, g_tau_mode);
    double ub = P.upper_bound();
    if (!std::isfinite(ub)) fail_tm("non-finite upper bound");
    if (ub < 0.0) { g_neg.fetch_add(1, std::memory_order_relaxed); return; }

    if (depth >= 24 && P.c0 > 0.0 && !mid_overlaps) {
        double mid[6]; for(int d=0;d<6;++d) mid[d]=0.5*(B.lo[d]+B.hi[d]);
        double pv = eval_P_point(mid[0], mid[1], mid[2], mid[3], mid[4], mid[5], g_tau_mode);
        if (pv > 0.0) {
            long long uc = g_uncert.fetch_add(1, std::memory_order_relaxed) + 1;
            if (uc <= g_uncert_cap) {
                printf("  GENUINE_POS depth=%d P(mid)=%+.6e tau=%d d5=%.12f a=%.12f b=%.12f t=[%.12f,%.12f,%.12f]\n",
                       depth, pv, g_tau_mode ? 1 : 0, mid[5], mid[0], mid[1], mid[2], mid[3], mid[4]);
                std::fflush(stdout);
            }
            return;
        }
    }

    if (depth >= g_max_depth) {
        long long uc = g_uncert.fetch_add(1, std::memory_order_relaxed) + 1;
        if (uc <= g_uncert_cap) {
            printf("  UNCERT depth=%d ub=%+.6e tau=%d d5=%.12f a=%.12f b=%.12f t=[%.12f,%.12f,%.12f]\n",
                   depth, ub, g_tau_mode ? 1 : 0, 0.5*(B.lo[5]+B.hi[5]), 0.5*(B.lo[0]+B.hi[0]), 0.5*(B.lo[1]+B.hi[1]),
                   0.5*(B.lo[2]+B.hi[2]), 0.5*(B.lo[3]+B.hi[3]), 0.5*(B.lo[4]+B.hi[4]));
            std::fflush(stdout);
        }
        return;
    }

    int best_d = 0;
    if (mid_overlaps && ov_split_dim >= 0 && P.c0 > 0.0) {
        best_d = ov_split_dim;
    } else {
        double sc[6]; P.dim_scores(sc);
        double rmag = std::max(std::fabs(P.rlo), std::fabs(P.rhi)), p_spread = 0.0;
        double max_w = 0.0, min_w = 1e30;
        int widest_d = 0;
        for(int d=0;d<6;++d) {
            p_spread = add_up(p_spread, sc[d]);
            double w = B.hi[d] - B.lo[d];
            if (w < min_w) min_w = w;
            double ww = w * (d==5 ? 1.2 : 1.0);
            if (ww > max_w) { max_w = ww; widest_d = d; }
        }
        if (rmag > 0.20 * p_spread || max_w > 12.0 * min_w) {
            best_d = widest_d;
        } else {
            double best_v = -1.0;
            for(int d=0;d<6;++d) if(sc[d]>best_v){best_v=sc[d]; best_d=d;}
        }
    }
    double m = 0.5*(B.lo[best_d] + B.hi[best_d]);
    Box6 L = B, R = B; L.hi[best_d] = m; R.lo[best_d] = m;
    if (ws_try_offload(R, depth + 1)) {
        certify_box(L, depth + 1);
    } else {
        certify_box(L, depth + 1);
        certify_box(R, depth + 1);
    }
}

static bool parse_double_rnd(const char* s, int rmode, double& out) {
    if (!s || !*s) return false;
    if (std::fesetround(rmode) || std::fegetround() != rmode) return false;
    char* end = nullptr;
    out = std::strtod(s, &end);
    bool ok = (end != s && *end == '\0' && std::isfinite(out));
    start_tm();
    return ok;
}
static bool parse_ll(const char* s, long long& out) {
    if (!s || !*s) return false;
    char* end = nullptr;
    out = std::strtoll(s, &end, 10);
    return (end != s && *end == '\0');
}

int main(int argc, char** argv) {
    if (!is_hex64(CERT_HDR_SHA256) || !is_hex64(CERT_SRC_SHA256)) {
        std::fprintf(stderr, "Invalid compile-time provenance SHA-256 macro!\n");
        return 2;
    }
    std::string bin_sha = compute_self_sha256(argv[0]);
    if (!is_hex64(bin_sha.c_str())) {
        std::fprintf(stderr, "Failed to compute runtime executable SHA-256!\n");
        return 2;
    }
    start_tm();
    init_tables();
    init_m6_mid();

    double d5_lo = 2.0, d5_hi = 2.55;
    double r_req_lo = 2.0, r_req_hi = 2.55;
    int bench_roots = 0, range_start = -1, range_end = -1, shard_k = 0, shard_m = 1;
    bool has_range = false;
    const char* mode_tag = "SLAB";
    int argi = 1;
    if (argi < argc && std::strcmp(argv[argi], "--tail") == 0) {
        g_tau_mode = true; mode_tag = "TAIL_TAU"; ++argi;
        if (argi >= argc || !parse_double_rnd(argv[argi++], FE_DOWNWARD, r_req_lo)) { std::fprintf(stderr, "Invalid --tail R_inf\n"); return 2; }
        r_req_hi = INFINITY;
        d5_lo = 0.0; d5_hi = div_up(1.0, r_req_lo);
    } else if (argi < argc && std::strcmp(argv[argi], "--tau-slab") == 0) {
        g_tau_mode = true; mode_tag = "TAU_SLAB"; ++argi;
        if (argi + 1 >= argc || !parse_double_rnd(argv[argi], FE_DOWNWARD, r_req_lo) || !parse_double_rnd(argv[argi+1], FE_UPWARD, r_req_hi)) {
            std::fprintf(stderr, "Invalid --tau-slab bounds\n"); return 2;
        }
        argi += 2;
        d5_lo = div_dn(1.0, r_req_hi); d5_hi = div_up(1.0, r_req_lo);
    } else {
        if (argi >= argc || !parse_double_rnd(argv[argi++], FE_DOWNWARD, r_req_lo)) { std::fprintf(stderr, "Invalid r_lo\n"); return 2; }
        if (argi >= argc || !parse_double_rnd(argv[argi++], FE_UPWARD, r_req_hi)) { std::fprintf(stderr, "Invalid r_hi\n"); return 2; }
        d5_lo = r_req_lo; d5_hi = r_req_hi;
    }
    while (argi < argc) {
        long long iv1 = 0, iv2 = 0;
        if (std::strcmp(argv[argi], "--shard") == 0 && argi + 2 < argc) {
            if (!parse_ll(argv[argi+1], iv1) || !parse_ll(argv[argi+2], iv2)) { std::fprintf(stderr, "Invalid --shard\n"); return 2; }
            shard_k = (int)iv1; shard_m = (int)iv2; argi += 3;
        } else if (std::strcmp(argv[argi], "--range") == 0 && argi + 2 < argc) {
            if (!parse_ll(argv[argi+1], iv1) || !parse_ll(argv[argi+2], iv2)) { std::fprintf(stderr, "Invalid --range\n"); return 2; }
            has_range = true; range_start = (int)iv1; range_end = (int)iv2; argi += 3;
        } else if (std::strcmp(argv[argi], "--bench") == 0 && argi + 1 < argc) {
            if (!parse_ll(argv[argi+1], iv1) || iv1 < 0 || iv1 > 1000000) { std::fprintf(stderr, "Invalid --bench\n"); return 2; }
            bench_roots = (int)iv1; argi += 2;
        } else if (std::strcmp(argv[argi], "--depth") == 0 && argi + 1 < argc) {
            if (!parse_ll(argv[argi+1], iv1) || iv1 < 0 || iv1 > 200) { std::fprintf(stderr, "Invalid --depth\n"); return 2; }
            g_max_depth = (int)iv1; argi += 2;
        } else if (std::strcmp(argv[argi], "--max-nodes") == 0 && argi + 1 < argc) {
            if (!parse_ll(argv[argi+1], iv1) || iv1 < 0) { std::fprintf(stderr, "Invalid --max-nodes\n"); return 2; }
            g_max_nodes = iv1; argi += 2;
        } else if (std::strcmp(argv[argi], "--cegar-cap") == 0 && argi + 1 < argc) {
            if (!parse_ll(argv[argi+1], iv1) || iv1 < 1) { std::fprintf(stderr, "Invalid --cegar-cap\n"); return 2; }
            g_uncert_cap = iv1; argi += 2;
        } else if (std::strcmp(argv[argi], "--no-recenter") == 0) {
            g_use_recenter = false; argi += 1;
        } else if (std::strcmp(argv[argi], "--threads") == 0 && argi + 1 < argc) {
            if (!parse_ll(argv[argi+1], iv1) || iv1 < 1 || iv1 > 256) { std::fprintf(stderr, "Invalid --threads (must be 1..256)\n"); return 2; }
            g_num_threads = (int)iv1; argi += 2;
        } else {
            std::fprintf(stderr, "Unknown or incomplete CLI option: %s\n", argv[argi]);
            return 2;
        }
    }

    if (g_num_threads < 1 || g_num_threads > 256 || !std::isfinite(d5_lo) || !std::isfinite(d5_hi) || !(d5_lo < d5_hi) ||
        (!g_tau_mode && !(d5_lo > 0.0)) || (g_tau_mode && !(d5_lo >= 0.0))) {
        std::fprintf(stderr, "Invalid or empty radial/tau range or thread count: [%g, %g], threads=%d\n", d5_lo, d5_hi, g_num_threads);
        return 2;
    }
    if (shard_m <= 0 || shard_k < 0 || shard_k >= shard_m) {
        std::fprintf(stderr, "Invalid shard: %d/%d\n", shard_k, shard_m);
        return 2;
    }
    finish_tm();
    if (!run_soundness_audit_all()) return 2;

    // Exact 7,200x C_{Ih} x V_I root partition:
    //   a in [0, A_MAX_HI], b in [0, B_MAX_HI] (NA=3, NB=4), t_i in [-T_I_HI, T_I_HI] (NT=4)
    //   Note: every root box is constructed via exact endpoint grid so adjacent roots share exact faces!
    std::vector<Box6> roots;
    const int NA = 3, NB = 4, NT = 4;
    double ag[NA+1], bg[NB+1], tg[NT+1];
    for (int i=0;i<=NA;++i) ag[i] = (i==0)?0.0:((i==NA)?A_MAX_HI:(A_MAX_HI*i/NA));
    for (int i=0;i<=NB;++i) bg[i] = (i==0)?0.0:((i==NB)?B_MAX_HI:(B_MAX_HI*i/NB));
    for (int i=0;i<=NT;++i) tg[i] = (i==0)?(-T_I_HI):((i==NT)?T_I_HI:(-T_I_HI + (2.0*T_I_HI)*i/NT));

    for(int ia=0;ia<NA;++ia) for(int ib=0;ib<NB;++ib){
        Box6 test_ab = {{ag[ia], bg[ib], 0, 0, 0, d5_lo}, {ag[ia+1], bg[ib+1], 0, 0, 0, d5_hi}};
        if (add_dn(mul_dn(PHI_IV.lo, test_ab.lo[0]), test_ab.lo[1]) > INV_PHI_IV.hi) continue;
        for(int i1=0;i1<NT;++i1) for(int i2=0;i2<NT;++i2) for(int i3=0;i3<NT;++i3){
            Box6 B = {{ag[ia], bg[ib], tg[i1], tg[i2], tg[i3], d5_lo},
                      {ag[ia+1], bg[ib+1], tg[i1+1], tg[i2+1], tg[i3+1], d5_hi}};
            if (box_outside_fundamental_domain(B)) continue;
            roots.push_back(B);
        }
    }

    if (!verify_bulk_root_grid(roots, d5_lo, d5_hi)) return 2;

    int total_roots = (int)roots.size();
    std::vector<int> idxs;
    if (has_range) {
        if (range_start >= 0 && range_end > range_start) {
            int rs = std::max(0, range_start), re = std::min(total_roots, range_end);
            for (int i = rs; i < re; ++i) idxs.push_back(i);
        }
    } else if (bench_roots > 0 && bench_roots < total_roots) {
        for (int i = 0; i < bench_roots; ++i) idxs.push_back((int)((long long)i*total_roots/bench_roots));
    } else {
        for (int i = 0; i < total_roots; ++i) if (i % shard_m == shard_k) idxs.push_back(i);
    }
    int run_n = (int)idxs.size();

    // Pre-split all 6 dimensions once (up to 64 sub-boxes per root -> ~36k work items)
    // for near-100% multi-core load balancing on heavy-tailed contact roots (exact zero-ULP bisection!).
    std::vector<Box6> work;
    work.reserve(idxs.size() * 64);
    for (int idx : idxs) {
        std::vector<Box6> cur;
        cur.push_back(roots[idx]);
        for (int dim = 0; dim < 6; ++dim) {
            std::vector<Box6> nxt;
            nxt.reserve(cur.size() * 2);
            for (const Box6& b : cur) {
                double m = 0.5 * (b.lo[dim] + b.hi[dim]);
                Box6 L = b, R = b; L.hi[dim] = m; R.lo[dim] = m;
                nxt.push_back(L); nxt.push_back(R);
            }
            cur.swap(nxt);
        }
        for (const Box6& b : cur) work.push_back(b);
    }
    int n_work = (int)work.size();

    auto t0_clk = std::chrono::steady_clock::now();
    int n_thr = g_num_threads;
    g_ws_stack.clear();
    g_ws_stack.reserve(work.size() + 4096);
    for (int k = (int)work.size() - 1; k >= 0; --k) g_ws_stack.push_back({work[k], 6});
    g_ws_active = 0;
    g_ws_done = false;
    g_ws_idle.store(0, std::memory_order_relaxed);
    std::vector<std::thread> pool;
    pool.reserve(n_thr);
    for (int t = 0; t < n_thr; ++t) {
        pool.emplace_back([&]() {
            start_tm();
            while (true) {
                WorkItem item;
                {
                    std::unique_lock<std::mutex> lk(g_ws_mtx);
                    while (g_ws_stack.empty() && !g_ws_done) {
                        if (g_ws_active == 0) {
                            g_ws_done = true;
                            g_ws_cv.notify_all();
                            break;
                        }
                        g_ws_idle.fetch_add(1, std::memory_order_relaxed);
                        g_ws_cv.wait(lk);
                        g_ws_idle.fetch_sub(1, std::memory_order_relaxed);
                    }
                    if (g_ws_done && g_ws_stack.empty()) break;
                    item = g_ws_stack.back();
                    g_ws_stack.pop_back();
                    g_ws_active++;
                }
                certify_box(item.B, item.depth);
                {
                    std::lock_guard<std::mutex> lk(g_ws_mtx);
                    g_ws_active--;
                    if (g_ws_active == 0 && g_ws_stack.empty()) {
                        g_ws_done = true;
                        g_ws_cv.notify_all();
                    }
                }
            }
            finish_tm();
        });
    }
    for (auto& th : pool) th.join();
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0_clk).count();
    double est = dt * ((double)total_roots / std::max(1, run_n));
    long long n_vis = g_visited.load(), n_tot = g_nodes.load();
    long long n_neg = g_neg.load(), n_ov = g_ov.load(), n_skip = g_skip.load(), n_dom = g_dom.load(), n_unc = g_uncert.load();
    bool capped = (g_max_nodes > 0 && n_tot >= g_max_nodes);
    finish_tm();
    bool partial = (run_n != 576 || total_roots != 576 || shard_m != 1 || shard_k != 0 || has_range || bench_roots > 0);
    bool queue_clean = (n_thr >= 1 && total_roots > 0 && run_n > 0 && n_work > 0 && g_ws_done && g_ws_active == 0 && g_ws_stack.empty());
    __int128 lhs_tree = (__int128)n_vis;
    __int128 rhs_tree = (__int128)2 * ((__int128)n_neg + (__int128)n_ov + (__int128)n_dom) - (__int128)n_work;
    bool tree_ok = (n_vis >= (long long)n_work && lhs_tree == rhs_tree);
    bool strict_pass = (!capped && !partial && g_max_nodes == 0 && queue_clean && n_unc == 0 && tree_ok);
    const char* status = capped ? "CAPPED" : ((n_unc == 0 && queue_clean && tree_ok) ? (partial ? "PARTIAL" : "PASS") : "FAIL");
    // Switch to FE_TONEAREST purely for human-readable decimal formatting (exact hex unaffected!)
    std::fesetround(FE_TONEAREST);
    if (g_tau_mode) {
        printf("COVERED_TAU_HEX=[%a, %a] (strictly covers r in [%a, %a], dec=[%.9f, %.9f])\n",
               d5_lo, d5_hi, r_req_lo, r_req_hi, r_req_lo, r_req_hi);
    } else {
        printf("COVERED_R_HEX=[%a, %a] (dec=[%.9f, %.9f])\n", d5_lo, d5_hi, d5_lo, d5_hi);
    }
    printf("%s [%.6f, %.6f] (%d/%d roots, shard %d/%d, %d threads): wall=%.3fs (est_full=%.2fs) | nodes=%lld (vis=%lld, %.0f/s) maxD=%d | neg=%lld ov=%lld skip=%lld dom=%lld uncert=%lld tree_ok=%d -> %s\n",
           mode_tag, d5_lo, d5_hi, run_n, total_roots, shard_k, shard_m, n_thr,
           dt, est, n_tot, n_vis, n_tot/std::max(1e-6, dt), g_reached_depth.load(),
           n_neg, n_ov, n_skip, n_dom, n_unc, (int)tree_ok, status);
    printf("PROVENANCE: header=%s hdr_sha256=%s src_sha256=%s bin_sha256=%s flags=recenter:%d,max_depth:%d,cegar_cap:%lld,max_nodes:%lld\n",
           CERT_HEADER, CERT_HDR_SHA256, CERT_SRC_SHA256, bin_sha.c_str(),
           g_use_recenter ? 1 : 0, g_max_depth, g_uncert_cap, g_max_nodes);
    if (strict_pass) return 0;
    return (capped || partial) ? 3 : 1;
}

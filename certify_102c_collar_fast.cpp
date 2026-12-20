/*
 * Pure-Algebraic, ZERO-FMA, Hardware FE_UPWARD 2-Chart Zero-Inflation Facet Collar
 * Certifier for Regular Dodecahedra (Tao 102c v2, I_h, S0+S1+S5+S6+S10+S12,
 * Syzygy-60, max_kt=13 / radial degree 26, cert_102c_m12_60grp_sealed_v4_d0.h).
 *
 * Certifies P(r u, R) < 0 on the EXACT separating-plane facet collar:
 *   r = (1 + tau) * r_c(u, R),  tau in [tau_lo, tau_hi] (e.g. [0, 0.02001]),
 * covering 100% of SO(3) x S^2 modulo (I_h x I_h)^+ x Z_2 via TWO smooth algebraic charts:
 *   1) Chart_FV: 0 <= q <= p <= 1, t_psi in [-tan(pi/10), tan(pi/10)], ua^2 + ub^2 <= 14 - 6*sqrt(5)
 *   2) Chart_EE (EE_pos & EE_neg): 0 <= s_a <= s_p <= 1/phi, t_th in [0, 1], ua^2 + ub^2 <= 14 - 6*sqrt(5)
 *      (with canonical frame B0_EE = I_3!)
 *
 * HIGHAM-GAMMA_N DIRECTED-ROUNDING DERIVATION (IEEE-754 binary64, FE_UPWARD, ZERO FMA):
 *   Under FE_UPWARD with zero FMA, u_dir = 2^-52 = 2.22045e-16, eta = 2^-1074 = 4.94e-324,
 *   gamma_n^dir = n*u_dir / (1 - n*u_dir):
 *     - add2/add3/add5 / scale_exact (n <= 2):           gamma_2^dir   = 4.44e-16 << 1.0e-14 (22x slack)
 *     - mul3 / mul_2d_3d (n <= 40):                      gamma_40^dir  = 8.88e-15 << 1.0e-13 (11x slack)
 *     - mul2 / mul5 / sqr5 / mul6 / collar d4 (n <= 225):gamma_225^dir = 5.00e-14 << 2.0e-13..3.0e-13 (4x-6x slack)
 *   Plus additive underflow cushions (1e-290 / 1e-280 >> n*eta ~ 1e-320).
 *
 * ZERO sin()/cos() in certification path! Pure algebraic TM3 + Full-CM3 degree-4 Chebyshev folding!
 * Mandatory compile-time SHA-256 macros + runtime FIPS-180-4 bin_sha256 + pinned 1152 roots +
 * exact __int128 binary-tree identity + TM mutation guards (E1/M1/M2/M3/M5/M8/REF).
 *
 * Compile (STRICTLY ZERO FMA, STRICT ROUNDING, MANDATORY SHA-256 PROVENANCE):
 *   clang++ -O2 -std=c++17 -frounding-math -ffp-contract=off -pthread \
 *     -DCERT_HEADER=\"cert_102c_m12_60grp_sealed_v4_d0.h\" \
 *     -DCERT_HDR_SHA256=\"<64-hex>\" -DCERT_SRC_SHA256=\"<64-hex>\" \
 *     certify_102c_collar_fast.cpp -o certify_102c_v2_collar
 */
#if !defined(__GNUC__) || defined(__clang__)
#pragma STDC FENV_ACCESS ON
#endif

#include <atomic>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
#include <algorithm>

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

#ifdef __FAST_MATH__
#error "Fast math invalidates directed interval arithmetic."
#endif
static_assert(FLT_EVAL_METHOD == 0 && std::numeric_limits<double>::is_iec559
  && std::numeric_limits<double>::digits == 53 && std::numeric_limits<double>::max_exponent == 1024,
  "binary64 with no excess precision required");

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

static void fail_tm(const char *msg) {
    std::fprintf(stderr, "COLLAR TM audit failed: %s\n", msg);
    std::abort();
}
static void start_tm() {
    if (std::fesetround(FE_UPWARD) || std::fegetround() != FE_UPWARD) fail_tm("rounding mode");
    volatile double one = 1., three = 3., two = 2., small = 0x1p-54, tiny = 0x1p-1074, half = .5;
    if (add_up(one, small) != 0x1.0000000000001p0 || add_dn(one, small) != 1. ||
        sub_up(one, -small) != 0x1.0000000000001p0 || sub_dn(one, -small) != 1. ||
        mul_up(tiny, half) != 0x1p-1074 || mul_dn(tiny, half) != 0. ||
        !(div_dn(one, three) < div_up(one, three)) ||
        !(sqrt_dn(two) < sqrt_up(two)))
        fail_tm("rounding or gradual underflow");
    if (std::feclearexcept(FE_ALL_EXCEPT)) fail_tm("clear exceptions");
}
static void finish_tm() {
    if (std::fegetround() != FE_UPWARD ||
        std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW))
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
    if (!(b.lo > 0.0)) fail_tm("nonpositive divisor");
    double lo = (a.lo >= 0.0) ? div_dn(a.lo, b.hi) : div_dn(a.lo, b.lo);
    double hi = (a.hi >= 0.0) ? div_up(a.hi, b.lo) : div_up(a.hi, b.hi);
    return Iv(lo, hi);
}
static inline Iv iv_sqrt(Iv a) { return Iv(sqrt_dn(a.lo), sqrt_up(a.hi)); }
static inline double iv_abs_up(Iv a) { return std::max(std::fabs(a.lo), std::fabs(a.hi)); }
static inline void fold_coeff(double lo, double hi, double& mid, double& rad_acc) {
    mid = 0.5 * (lo + hi);
    double e1 = sub_up(hi, mid), e2 = sub_up(mid, lo);
    rad_acc = add_up(rad_acc, (e1 > e2) ? e1 : e2);
}

// ===========================================================================
// 2. Exact Outward-Rounded 102c Dodecahedron Collar Geometry Constants
//    (Generated in 80-digit mpmath & verified against ih_core to < 1e-12!)
// ===========================================================================
static constexpr CertIv Q0_FV_IV[3][3] = {
  {{0.00000000000000000e+00, 0.00000000000000000e+00}, {1.00000000000000000e+00, 1.00000000000000000e+00}, {0.00000000000000000e+00, 0.00000000000000000e+00}},
  {{5.25731112119133592e-01, 5.25731112119133703e-01}, {0.00000000000000000e+00, 0.00000000000000000e+00}, {8.50650808352039878e-01, 8.50650808352039989e-01}},
  {{8.50650808352039878e-01, 8.50650808352039989e-01}, {0.00000000000000000e+00, 0.00000000000000000e+00}, {-5.25731112119133703e-01, -5.25731112119133592e-01}},
};
static constexpr CertIv U0_V0_IV[3][3] = {
  {{5.77350269189625731e-01, 5.77350269189625842e-01}, {-7.55761314076170754e-01, -7.55761314076170643e-01}, {3.09016994374947396e-01, 3.09016994374947451e-01}},
  {{5.77350269189625731e-01, 5.77350269189625842e-01}, {1.10264089708267912e-01, 1.10264089708267926e-01}, {-8.09016994374947451e-01, -8.09016994374947340e-01}},
  {{5.77350269189625731e-01, 5.77350269189625842e-01}, {6.45497224367902800e-01, 6.45497224367902911e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}},
};
// LK_FV_IV[k] = U0_V0^T @ M_V0[k] (note LK[0][2] == 0 identically!)
static constexpr CertIv LK_FV_IV[3][3] = {
  {{7.94654472291766112e-01, 7.94654472291766223e-01}, {6.07061998206686160e-01, 6.07061998206686271e-01}, {0.0, 0.0}},
  {{7.94654472291766112e-01, 7.94654472291766223e-01}, {-3.03530999103343135e-01, -3.03530999103343080e-01}, {5.25731112119133592e-01, 5.25731112119133703e-01}},
  {{7.94654472291766112e-01, 7.94654472291766223e-01}, {-3.03530999103343135e-01, -3.03530999103343080e-01}, {-5.25731112119133703e-01, -5.25731112119133592e-01}},
};
static constexpr CertIv TWO_OVER_S5_IV = {8.94427190999915855e-01, 8.94427190999915966e-01};
static constexpr CertIv SQRT_1_INVPHI2_IV = {1.17557050458494605e+00, 1.17557050458494627e+00};
static constexpr double R2_DISK_HI = 5.83592135001261836e-01;  // exact outward upper bound on 14 - 6*sqrt(5)
static constexpr double R_OUT_2_HI = 2.51681714472963813e+00;  // exact outward upper bound on 2*R_OUT
static constexpr double TAN_PI10_HI_C = 3.24919696232906341e-01;
static constexpr double INV_PHI_HI_C = 6.18033988749894903e-01;

// Exact outward-rounded V10 (10 antipodal vertex pairs of unit-inradius D) & E15 (15 edge directions):
static constexpr CertIv V10_IV[10][3] = {
  {{7.26542528005360788e-01, 7.26542528005360899e-01}, {7.26542528005360788e-01, 7.26542528005360899e-01}, {7.26542528005360788e-01, 7.26542528005360899e-01}},
  {{7.26542528005360788e-01, 7.26542528005360899e-01}, {7.26542528005360788e-01, 7.26542528005360899e-01}, {-7.26542528005360899e-01, -7.26542528005360788e-01}},
  {{7.26542528005360788e-01, 7.26542528005360899e-01}, {-7.26542528005360899e-01, -7.26542528005360788e-01}, {7.26542528005360788e-01, 7.26542528005360899e-01}},
  {{-7.26542528005360899e-01, -7.26542528005360788e-01}, {7.26542528005360788e-01, 7.26542528005360899e-01}, {7.26542528005360788e-01, 7.26542528005360899e-01}},
  {{0.00000000000000000e+00, 0.00000000000000000e+00}, {1.17557050458494605e+00, 1.17557050458494627e+00}, {4.49027976579585320e-01, 4.49027976579585375e-01}},
  {{0.00000000000000000e+00, 0.00000000000000000e+00}, {1.17557050458494605e+00, 1.17557050458494627e+00}, {-4.49027976579585375e-01, -4.49027976579585320e-01}},
  {{1.17557050458494605e+00, 1.17557050458494627e+00}, {4.49027976579585320e-01, 4.49027976579585375e-01}, {0.00000000000000000e+00, 0.00000000000000000e+00}},
  {{1.17557050458494605e+00, 1.17557050458494627e+00}, {-4.49027976579585375e-01, -4.49027976579585320e-01}, {0.00000000000000000e+00, 0.00000000000000000e+00}},
  {{4.49027976579585320e-01, 4.49027976579585375e-01}, {0.00000000000000000e+00, 0.00000000000000000e+00}, {1.17557050458494605e+00, 1.17557050458494627e+00}},
  {{-4.49027976579585375e-01, -4.49027976579585320e-01}, {0.00000000000000000e+00, 0.00000000000000000e+00}, {1.17557050458494605e+00, 1.17557050458494627e+00}},
};
static constexpr CertIv E15_IV[15][3] = {
  {{1.00000000000000000e+00, 1.00000000000000000e+00}, {0.00000000000000000e+00, 0.00000000000000000e+00}, {0.00000000000000000e+00, 0.00000000000000000e+00}},
  {{0.00000000000000000e+00, 0.00000000000000000e+00}, {1.00000000000000000e+00, 1.00000000000000000e+00}, {0.00000000000000000e+00, 0.00000000000000000e+00}},
  {{0.00000000000000000e+00, 0.00000000000000000e+00}, {0.00000000000000000e+00, 0.00000000000000000e+00}, {1.00000000000000000e+00, 1.00000000000000000e+00}},
  {{5.00000000000000000e-01, 5.00000000000000000e-01}, {3.09016994374947396e-01, 3.09016994374947451e-01}, {8.09016994374947340e-01, 8.09016994374947451e-01}},
  {{8.09016994374947340e-01, 8.09016994374947451e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}, {3.09016994374947396e-01, 3.09016994374947451e-01}},
  {{3.09016994374947396e-01, 3.09016994374947451e-01}, {8.09016994374947340e-01, 8.09016994374947451e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}},
  {{5.00000000000000000e-01, 5.00000000000000000e-01}, {3.09016994374947396e-01, 3.09016994374947451e-01}, {-8.09016994374947451e-01, -8.09016994374947340e-01}},
  {{-8.09016994374947451e-01, -8.09016994374947340e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}, {3.09016994374947396e-01, 3.09016994374947451e-01}},
  {{3.09016994374947396e-01, 3.09016994374947451e-01}, {-8.09016994374947451e-01, -8.09016994374947340e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}},
  {{5.00000000000000000e-01, 5.00000000000000000e-01}, {-3.09016994374947451e-01, -3.09016994374947396e-01}, {8.09016994374947340e-01, 8.09016994374947451e-01}},
  {{8.09016994374947340e-01, 8.09016994374947451e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}, {-3.09016994374947451e-01, -3.09016994374947396e-01}},
  {{-3.09016994374947451e-01, -3.09016994374947396e-01}, {8.09016994374947340e-01, 8.09016994374947451e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}},
  {{5.00000000000000000e-01, 5.00000000000000000e-01}, {-3.09016994374947451e-01, -3.09016994374947396e-01}, {-8.09016994374947451e-01, -8.09016994374947340e-01}},
  {{-8.09016994374947451e-01, -8.09016994374947340e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}, {-3.09016994374947451e-01, -3.09016994374947396e-01}},
  {{-3.09016994374947451e-01, -3.09016994374947396e-01}, {-8.09016994374947451e-01, -8.09016994374947340e-01}, {5.00000000000000000e-01, 5.00000000000000000e-01}},
};
static double V10_MID[10][3], E15_MID[15][3], M6_MID[6][3];

// ===========================================================================
// 3. Index Tables & Full-CM3 Degree-4 Chebyshev Folding Tables
// ===========================================================================
static int Q2_IDX[2][2], C2_IDX[2][2][2];
static const int Q2_I[3]={0,0,1}, Q2_J[3]={0,1,1};
static const int C2_I[4]={0,0,0,1}, C2_J[4]={0,0,1,1}, C2_K[4]={0,1,1,1};
static int Q3_IDX[3][3], Q3_I[6], Q3_J[6], C3_IDX[3][3][3], C3_I[10], C3_J[10], C3_K[10];
static int Q5_IDX[5][5], Q5_I[15], Q5_J[15], C5_IDX[5][5][5], C5_I[35], C5_J[35], C5_K[35];
static int C5_IQ[5][15], C5_Q2_I5[3][5], C5_Q3_I5[6][5];
static int Q6_IDX[6][6], Q6_I[21], Q6_J[21], C6_IDX[6][6][6], C6_I[56], C6_J[56], C6_K[56];
static int C6_IQ[6][21], C6_Q5_I6[15][6];
static int M2_2to5[3], M3_2to5[4], M2_3to5[6], M3_3to5[10], M2_5to6[15], M3_5to6[35];

static int D4_2_IDX[2][2][2][2], D4_2_V[5][4];
static int D4_3_IDX[3][3][3][3], D4_3_V[15][4];
static int D4_5_IDX[5][5][5][5], D4_5_V[70][4];
static uint8_t D4_5_IC[5][35], D4_5_QQ[15][15];
struct D4FoldRule5 { double c0_w, q1_w, q2_w, rem_w; uint8_t q1_idx, q2_idx; };
static D4FoldRule5 D4_5_RULE[70];

static void init_tables() {
    for (int i=0;i<10;++i) for (int c=0;c<3;++c) V10_MID[i][c] = 0.5*(V10_IV[i][c].lo + V10_IV[i][c].hi);
    for (int i=0;i<15;++i) for (int c=0;c<3;++c) E15_MID[i][c] = 0.5*(E15_IV[i][c].lo + E15_IV[i][c].hi);
    for (int i=0;i<6;++i)  for (int c=0;c<3;++c) M6_MID[i][c]  = 0.5*(M6_IV[i][c].lo  + M6_IV[i][c].hi);

    int id = 0;
    for(int a=0;a<2;++a) for(int b=a;b<2;++b) for(int c=b;c<2;++c) for(int d=c;d<2;++d) {
        D4_2_V[id][0]=a; D4_2_V[id][1]=b; D4_2_V[id][2]=c; D4_2_V[id][3]=d;
        int p[4]={a,b,c,d}; do { D4_2_IDX[p[0]][p[1]][p[2]][p[3]] = id; } while (std::next_permutation(p, p+4));
        ++id;
    }
    id = 0;
    for(int a=0;a<3;++a) for(int b=a;b<3;++b) for(int c=b;c<3;++c) for(int d=c;d<3;++d) {
        D4_3_V[id][0]=a; D4_3_V[id][1]=b; D4_3_V[id][2]=c; D4_3_V[id][3]=d;
        int p[4]={a,b,c,d}; do { D4_3_IDX[p[0]][p[1]][p[2]][p[3]] = id; } while (std::next_permutation(p, p+4));
        ++id;
    }
    id = 0;
    for(int a=0;a<5;++a) for(int b=a;b<5;++b) for(int c=b;c<5;++c) for(int d=c;d<5;++d) {
        D4_5_V[id][0]=a; D4_5_V[id][1]=b; D4_5_V[id][2]=c; D4_5_V[id][3]=d;
        int p[4]={a,b,c,d}; do { D4_5_IDX[p[0]][p[1]][p[2]][p[3]] = id; } while (std::next_permutation(p, p+4));
        ++id;
    }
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
    for(int i=0;i<6;++i) for(int q6=0;q6<21;++q6) C6_IQ[i][q6]=C6_IDX[i][Q6_I[q6]][Q6_J[q6]];
    for(int q5=0;q5<15;++q5) for(int j=0;j<6;++j) C6_Q5_I6[q5][j]=C6_IDX[Q5_I[q5]][Q5_J[q5]][j];
    for(int i=0;i<3;++i) M2_2to5[i]=Q5_IDX[Q2_I[i]][Q2_J[i]];
    for(int i=0;i<4;++i) M3_2to5[i]=C5_IDX[C2_I[i]][C2_J[i]][C2_K[i]];
    for(int i=0;i<6;++i) M2_3to5[i]=Q5_IDX[Q3_I[i]+2][Q3_J[i]+2];
    for(int i=0;i<10;++i) M3_3to5[i]=C5_IDX[C3_I[i]+2][C3_J[i]+2][C3_K[i]+2];
    for(int i=0;i<15;++i) M2_5to6[i]=Q6_IDX[Q5_I[i]][Q5_J[i]];
    for(int i=0;i<35;++i) M3_5to6[i]=C6_IDX[C5_I[i]][C5_J[i]][C5_K[i]];
    for(int i=0;i<5;++i) for(int c5=0;c5<35;++c5) D4_5_IC[i][c5] = (uint8_t)D4_5_IDX[i][C5_I[c5]][C5_J[c5]][C5_K[c5]];
    for(int q1=0;q1<15;++q1) for(int q2=0;q2<15;++q2) D4_5_QQ[q1][q2] = (uint8_t)D4_5_IDX[Q5_I[q1]][Q5_J[q1]][Q5_I[q2]][Q5_J[q2]];
    for(int k=0;k<70;++k) {
        int p0=D4_5_V[k][0], p1=D4_5_V[k][1], p2=D4_5_V[k][2], p3=D4_5_V[k][3];
        D4FoldRule5 f = {0.0, 0.0, 0.0, 1.0, 0, 0};
        if (p0==p3) { f = {-0.125, 1.0, 0.0, 0.125, (uint8_t)Q5_IDX[p0][p0], 0}; }
        else if (p0==p2) { f = {0.0, 0.75, 0.0, 0.25, (uint8_t)Q5_IDX[p0][p3], 0}; }
        else if (p1==p3) { f = {0.0, 0.75, 0.0, 0.25, (uint8_t)Q5_IDX[p0][p1], 0}; }
        else if (p0==p1 && p2==p3) { f = {-0.25, 0.5, 0.5, 0.25, (uint8_t)Q5_IDX[p0][p0], (uint8_t)Q5_IDX[p2][p2]}; }
        else if (p0==p1) { f = {0.0, 0.5, 0.0, 0.5, (uint8_t)Q5_IDX[p2][p3], 0}; }
        else if (p1==p2) { f = {0.0, 0.5, 0.0, 0.5, (uint8_t)Q5_IDX[p0][p3], 0}; }
        else if (p2==p3) { f = {0.0, 0.5, 0.0, 0.5, (uint8_t)Q5_IDX[p0][p1], 0}; }
        D4_5_RULE[k] = f;
    }
}

// ===========================================================================
// 4. Higham-gamma_n Full-CM3 Taylor Models (2D, 3D, 5D, 6D)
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
    TM3_2D r; r.c0=a.c0+b.c0;
    for(int i=0;i<2;++i) r.c1[i]=a.c1[i]+b.c1[i];
    for(int q=0;q<3;++q) r.c2[q]=a.c2[q]+b.c2[q];
    for(int c=0;c<4;++c) r.c3[c]=a.c3[c]+b.c3[c];
    double mag=add_up(add_up(std::fabs(a.c0),std::fabs(b.c0)),add_up(add_up(a.b1(),b.b1()),add_up(add_up(a.b2(),b.b2()),add_up(a.b3(),b.b3()))));
    double re=add_up(mul_up(1.0e-14,mag),1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_2D scale2_iv(const TM3_2D& t, Iv s) {
    TM3_2D r; double re=0.0;
    Iv p=iv_mul(Iv(t.c0),s); fold_coeff(p.lo,p.hi,r.c0,re);
    for(int i=0;i<2;++i){ p=iv_mul(Iv(t.c1[i]),s); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    for(int q=0;q<3;++q){ p=iv_mul(Iv(t.c2[q]),s); fold_coeff(p.lo,p.hi,r.c2[q],re); }
    for(int c=0;c<4;++c){ p=iv_mul(Iv(t.c3[c]),s); fold_coeff(p.lo,p.hi,r.c3[c],re); }
    Iv rr=iv_mul(Iv(t.rlo,t.rhi),s);
    r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline TM3_2D mul2(const TM3_2D& a, const TM3_2D& b) {
    TM3_2D r; r.c0=a.c0*b.c0;
    for(int i=0;i<2;++i) r.c1[i]=a.c0*b.c1[i]+a.c1[i]*b.c0;
    for(int q=0;q<3;++q) r.c2[q]=a.c0*b.c2[q]+a.c2[q]*b.c0;
    for(int i=0;i<2;++i) for(int j=0;j<2;++j) r.c2[Q2_IDX[i][j]]+=a.c1[i]*b.c1[j];
    for(int c=0;c<4;++c) r.c3[c]=a.c0*b.c3[c]+a.c3[c]*b.c0;
    for(int i=0;i<2;++i) for(int q=0;q<3;++q) r.c3[C2_IDX[i][Q2_I[q]][Q2_J[q]]]+=a.c1[i]*b.c2[q]+a.c2[q]*b.c1[i];
    double d4[5]={};
    for(int i=0;i<2;++i) for(int c=0;c<4;++c) d4[D4_2_IDX[i][C2_I[c]][C2_J[c]][C2_K[c]]]+=a.c1[i]*b.c3[c]+a.c3[c]*b.c1[i];
    for(int q1=0;q1<3;++q1) for(int q2=0;q2<3;++q2) d4[D4_2_IDX[Q2_I[q1]][Q2_J[q1]][Q2_I[q2]][Q2_J[q2]]]+=a.c2[q1]*b.c2[q2];
    double rem4=0.0;
    for(int id=0;id<5;++id) {
        double v=d4[id]; int p0=D4_2_V[id][0],p1=D4_2_V[id][1],p2=D4_2_V[id][2],p3=D4_2_V[id][3];
        if (p0==p3) { r.c0-=0.125*v; r.c2[Q2_IDX[p0][p0]]+=v; rem4=add_up(rem4,mul_up(0.125,std::fabs(v))); }
        else if (p0==p2) { r.c2[Q2_IDX[p0][p3]]+=0.75*v; rem4=add_up(rem4,mul_up(0.25,std::fabs(v))); }
        else if (p1==p3) { r.c2[Q2_IDX[p0][p1]]+=0.75*v; rem4=add_up(rem4,mul_up(0.25,std::fabs(v))); }
        else { r.c0-=0.25*v; r.c2[Q2_IDX[p0][p0]]+=0.5*v; r.c2[Q2_IDX[p2][p2]]+=0.5*v; rem4=add_up(rem4,mul_up(0.25,std::fabs(v))); }
    }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(rem4,add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM3_2D inv_sqrt2(const TM3_2D& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inv_sqrt2 hull");
    double x0=x.c0; TM3_2D dx=x; dx.c0=0; TM3_2D dx2=mul2(dx,dx), dx3=mul2(dx2,dx);
    Iv s0=iv_sqrt(Iv(x0)), s0_3=iv_mul(s0,Iv(x0)), s0_5=iv_mul(s0_3,Iv(x0)), s0_7=iv_mul(s0_5,Iv(x0));
    Iv f0=iv_div_pos(Iv(1),s0), f1=iv_neg(iv_div_pos(Iv(0.5),s0_3)), f2=iv_div_pos(Iv(0.375),s0_5), f3=iv_neg(iv_div_pos(Iv(0.3125),s0_7));
    Iv sI=iv_sqrt(Ivx), sI_9=iv_mul(sI,iv_sqr(iv_sqr(Ivx)));
    Iv rem4=iv_mul(iv_div_pos(Iv(35.0/128.0),sI_9), iv_sqr(iv_sqr(dx.range())));
    TM3_2D r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re); r.rlo=-re; r.rhi=re;
    r=add2(r,scale2_iv(dx,f1)); r=add2(r,scale2_iv(dx2,f2)); r=add2(r,scale2_iv(dx3,f3));
    r.rlo=add_dn(r.rlo,rem4.lo); r.rhi=add_up(r.rhi,rem4.hi); return r;
}

struct TM3_3D {
    double c0, c1[3], c2[6], c3[10], rlo, rhi;
    TM3_3D() : c0(0), rlo(0), rhi(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    static TM3_3D con(double v) { TM3_3D r; r.c0=v; return r; }
    static TM3_3D con_iv(Iv v) { TM3_3D r; double re=0; fold_coeff(v.lo,v.hi,r.c0,re); r.rlo=-re; r.rhi=re; return r; }
    static TM3_3D var(double mid, double hw, int idx) { TM3_3D r; r.c0=mid; r.c1[idx]=hw; return r; }
    inline double b1() const { return add_up(add_up(std::fabs(c1[0]),std::fabs(c1[1])),std::fabs(c1[2])); }
    inline double b2() const { double s=0; for(int q=0;q<6;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double b3() const { double s=0; for(int c=0;c<10;++c) s=add_up(s,std::fabs(c3[c])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo),std::fabs(rhi)); }
    inline Iv range() const { double p=add_up(add_up(b1(),b2()),b3()); return Iv(sub_dn(add_dn(c0,rlo),p), add_up(add_up(c0,rhi),p)); }
};
static inline TM3_3D neg3(const TM3_3D& a) {
    TM3_3D r=a; r.c0=-a.c0; for(int i=0;i<3;++i)r.c1[i]=-a.c1[i]; for(int q=0;q<6;++q)r.c2[q]=-a.c2[q]; for(int c=0;c<10;++c)r.c3[c]=-a.c3[c];
    r.rlo=-a.rhi; r.rhi=-a.rlo; return r;
}
static inline TM3_3D add3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D r; r.c0=a.c0+b.c0;
    for(int i=0;i<3;++i) r.c1[i]=a.c1[i]+b.c1[i];
    for(int q=0;q<6;++q) r.c2[q]=a.c2[q]+b.c2[q];
    for(int c=0;c<10;++c) r.c3[c]=a.c3[c]+b.c3[c];
    double mag=add_up(add_up(std::fabs(a.c0),std::fabs(b.c0)),add_up(add_up(a.b1(),b.b1()),add_up(add_up(a.b2(),b.b2()),add_up(a.b3(),b.b3()))));
    double re=add_up(mul_up(1.0e-14,mag),1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_3D sub3(const TM3_3D& a, const TM3_3D& b) { return add3(a, neg3(b)); }
static inline TM3_3D scale3_exact(const TM3_3D& a, double s) {
    TM3_3D r; r.c0=a.c0*s;
    for(int i=0;i<3;++i) r.c1[i]=a.c1[i]*s;
    for(int q=0;q<6;++q) r.c2[q]=a.c2[q]*s;
    for(int c=0;c<10;++c) r.c3[c]=a.c3[c]*s;
    double at=add_up(std::fabs(a.c0),add_up(a.b1(),add_up(a.b2(),a.b3())));
    double re=add_up(mul_up(1.0e-14,mul_up(at,std::fabs(s))),1.0e-290);
    Iv rr=iv_mul(Iv(a.rlo,a.rhi),Iv(s)); r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline TM3_3D scale3_iv(const TM3_3D& t, Iv s) {
    TM3_3D r; double re=0.0;
    Iv p=iv_mul(Iv(t.c0),s); fold_coeff(p.lo,p.hi,r.c0,re);
    for(int i=0;i<3;++i){ p=iv_mul(Iv(t.c1[i]),s); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    for(int q=0;q<6;++q){ p=iv_mul(Iv(t.c2[q]),s); fold_coeff(p.lo,p.hi,r.c2[q],re); }
    for(int c=0;c<10;++c){ p=iv_mul(Iv(t.c3[c]),s); fold_coeff(p.lo,p.hi,r.c3[c],re); }
    Iv rr=iv_mul(Iv(t.rlo,t.rhi),s);
    r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline TM3_3D mul3(const TM3_3D& a, const TM3_3D& b) {
    TM3_3D r; r.c0=a.c0*b.c0;
    for(int i=0;i<3;++i) r.c1[i]=a.c0*b.c1[i]+a.c1[i]*b.c0;
    for(int q=0;q<6;++q) r.c2[q]=a.c0*b.c2[q]+a.c2[q]*b.c0;
    for(int i=0;i<3;++i) for(int j=0;j<3;++j) r.c2[Q3_IDX[i][j]]+=a.c1[i]*b.c1[j];
    for(int c=0;c<10;++c) r.c3[c]=a.c0*b.c3[c]+a.c3[c]*b.c0;
    for(int i=0;i<3;++i) for(int q=0;q<6;++q) r.c3[C3_IDX[i][Q3_I[q]][Q3_J[q]]]+=a.c1[i]*b.c2[q]+a.c2[q]*b.c1[i];
    double d4[15]={};
    for(int i=0;i<3;++i) for(int c=0;c<10;++c) d4[D4_3_IDX[i][C3_I[c]][C3_J[c]][C3_K[c]]]+=a.c1[i]*b.c3[c]+a.c3[c]*b.c1[i];
    for(int q1=0;q1<6;++q1) for(int q2=0;q2<6;++q2) d4[D4_3_IDX[Q3_I[q1]][Q3_J[q1]][Q3_I[q2]][Q3_J[q2]]]+=a.c2[q1]*b.c2[q2];
    double rem4=0.0;
    for(int id=0;id<15;++id) {
        double v=d4[id]; int p0=D4_3_V[id][0],p1=D4_3_V[id][1],p2=D4_3_V[id][2],p3=D4_3_V[id][3];
        if (p0==p3) { r.c0-=0.125*v; r.c2[Q3_IDX[p0][p0]]+=v; rem4=add_up(rem4,mul_up(0.125,std::fabs(v))); }
        else if (p0==p2) { r.c2[Q3_IDX[p0][p3]]+=0.75*v; rem4=add_up(rem4,mul_up(0.25,std::fabs(v))); }
        else if (p1==p3) { r.c2[Q3_IDX[p0][p1]]+=0.75*v; rem4=add_up(rem4,mul_up(0.25,std::fabs(v))); }
        else if (p0==p1 && p2==p3) { r.c0-=0.25*v; r.c2[Q3_IDX[p0][p0]]+=0.5*v; r.c2[Q3_IDX[p2][p2]]+=0.5*v; rem4=add_up(rem4,mul_up(0.25,std::fabs(v))); }
        else if (p0==p1) { r.c2[Q3_IDX[p2][p3]]+=0.5*v; rem4=add_up(rem4,mul_up(0.5,std::fabs(v))); }
        else if (p1==p2) { r.c2[Q3_IDX[p0][p3]]+=0.5*v; rem4=add_up(rem4,mul_up(0.5,std::fabs(v))); }
        else if (p2==p3) { r.c2[Q3_IDX[p0][p1]]+=0.5*v; rem4=add_up(rem4,mul_up(0.5,std::fabs(v))); }
        else { rem4=add_up(rem4,std::fabs(v)); }
    }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(rem4,add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static TM3_3D inv3(const TM3_3D& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inv3 hull");
    double x0=x.c0; TM3_3D dx=x; dx.c0=0; TM3_3D dx2=mul3(dx,dx), dx3=mul3(dx2,dx);
    Iv x0i(x0), x02=iv_sqr(x0i), x03=iv_mul(x02,x0i), x04=iv_sqr(x02);
    Iv f0=iv_div_pos(Iv(1),x0i), f1=iv_neg(iv_div_pos(Iv(1),x02)), f2=iv_div_pos(Iv(1),x03), f3=iv_neg(iv_div_pos(Iv(1),x04));
    Iv rem4=iv_mul(iv_div_pos(Iv(1),iv_mul(iv_sqr(iv_sqr(Ivx)),Ivx)), iv_sqr(iv_sqr(dx.range())));
    TM3_3D r; double re=0; fold_coeff(f0.lo,f0.hi,r.c0,re); r.rlo=-re; r.rhi=re;
    r=add3(r,scale3_iv(dx,f1)); r=add3(r,scale3_iv(dx2,f2)); r=add3(r,scale3_iv(dx3,f3));
    r.rlo=add_dn(r.rlo,rem4.lo); r.rhi=add_up(r.rhi,rem4.hi); return r;
}
static TM3_3D inv_sqrt3(const TM3_3D& x) {
    Iv Ivx=x.range(); if (!(Ivx.lo > 0. && Ivx.lo <= x.c0 && x.c0 <= Ivx.hi)) fail_tm("inv_sqrt3 hull");
    double x0=x.c0; TM3_3D dx=x; dx.c0=0; TM3_3D dx2=mul3(dx,dx), dx3=mul3(dx2,dx);
    Iv s0=iv_sqrt(Iv(x0)), s0_3=iv_mul(s0,Iv(x0)), s0_5=iv_mul(s0_3,Iv(x0)), s0_7=iv_mul(s0_5,Iv(x0));
    Iv f0=iv_div_pos(Iv(1),s0), f1=iv_neg(iv_div_pos(Iv(0.5),s0_3)), f2=iv_div_pos(Iv(0.375),s0_5), f3=iv_neg(iv_div_pos(Iv(0.3125),s0_7));
    Iv sI=iv_sqrt(Ivx), sI_9=iv_mul(sI,iv_sqr(iv_sqr(Ivx)));
    Iv rem4=iv_mul(iv_div_pos(Iv(35.0/128.0),sI_9), iv_sqr(iv_sqr(dx.range())));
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
    inline double rmag() const { return std::max(std::fabs(rlo),std::fabs(rhi)); }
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
    TM3_5D r; r.c0=a.c0+b.c0;
    for(int i=0;i<5;++i) r.c1[i]=a.c1[i]+b.c1[i];
    for(int q=0;q<15;++q) r.c2[q]=a.c2[q]+b.c2[q];
    for(int c=0;c<35;++c) r.c3[c]=a.c3[c]+b.c3[c];
    double mag=add_up(add_up(std::fabs(a.c0),std::fabs(b.c0)),add_up(add_up(a.b1(),b.b1()),add_up(add_up(a.b2(),b.b2()),add_up(a.b3(),b.b3()))));
    double re=add_up(mul_up(1.0e-14,mag),1.0e-290);
    r.rlo=sub_dn(add_dn(a.rlo,b.rlo),re); r.rhi=add_up(add_up(a.rhi,b.rhi),re); return r;
}
static inline TM3_5D neg5(const TM3_5D& a) {
    TM3_5D r=a; r.c0=-a.c0; for(int i=0;i<5;++i)r.c1[i]=-a.c1[i]; for(int q=0;q<15;++q)r.c2[q]=-a.c2[q]; for(int c=0;c<35;++c)r.c3[c]=-a.c3[c];
    r.rlo=-a.rhi; r.rhi=-a.rlo; return r;
}
static inline TM3_5D sub5(const TM3_5D& a, const TM3_5D& b) { return add5(a, neg5(b)); }
static inline TM3_5D scale5_iv(const TM3_5D& t, Iv s) {
    TM3_5D r; double re=0.0;
    Iv p=iv_mul(Iv(t.c0),s); fold_coeff(p.lo,p.hi,r.c0,re);
    for(int i=0;i<5;++i){ p=iv_mul(Iv(t.c1[i]),s); fold_coeff(p.lo,p.hi,r.c1[i],re); }
    for(int q=0;q<15;++q){ p=iv_mul(Iv(t.c2[q]),s); fold_coeff(p.lo,p.hi,r.c2[q],re); }
    for(int c=0;c<35;++c){ p=iv_mul(Iv(t.c3[c]),s); fold_coeff(p.lo,p.hi,r.c3[c],re); }
    Iv rr=iv_mul(Iv(t.rlo,t.rhi),s);
    r.rlo=sub_dn(rr.lo,re); r.rhi=add_up(rr.hi,re); return r;
}
static inline void acc_scaled5_iv(TM3_5D& dst, const TM3_5D& src, Iv s) {
    if (s.lo == 0.0 && s.hi == 0.0) return;
    double sm = 0.5 * (s.lo + s.hi);
    double se = std::max(sub_up(s.hi, sm), sub_up(sm, s.lo));
    if (se < 0.0) se = 0.0;
    dst.c0 += src.c0 * sm;
    for(int i=0;i<5;++i) dst.c1[i] += src.c1[i] * sm;
    for(int q=0;q<15;++q) dst.c2[q] += src.c2[q] * sm;
    for(int c=0;c<35;++c) dst.c3[c] += src.c3[c] * sm;
    double st = add_up(std::fabs(src.c0), add_up(src.b1(), add_up(src.b2(), src.b3())));
    double dt = add_up(std::fabs(dst.c0), add_up(dst.b1(), add_up(dst.b2(), dst.b3())));
    double prod = mul_up(st, iv_abs_up(s));
    double re = add_up(mul_up(se, st), add_up(mul_up(2.0e-13, add_up(prod, dt)), 1.0e-285));
    Iv rr = iv_mul(Iv(src.rlo, src.rhi), s);
    dst.rlo = sub_dn(add_dn(dst.rlo, rr.lo), re);
    dst.rhi = add_up(add_up(dst.rhi, rr.hi), re);
}
static inline TM3_5D mul_2d_3d(const TM3_2D& a, const TM3_3D& b) {
    TM3_5D r; r.c0=a.c0*b.c0;
    for(int i=0;i<2;++i) r.c1[i]=a.c1[i]*b.c0;
    for(int j=0;j<3;++j) r.c1[j+2]=a.c0*b.c1[j];
    for(int q=0;q<3;++q) r.c2[M2_2to5[q]]=a.c2[q]*b.c0;
    for(int q=0;q<6;++q) r.c2[M2_3to5[q]]=a.c0*b.c2[q];
    for(int i=0;i<2;++i) for(int j=0;j<3;++j) r.c2[Q5_IDX[i][j+2]]=a.c1[i]*b.c1[j];
    for(int c=0;c<4;++c) r.c3[M3_2to5[c]]=a.c3[c]*b.c0;
    for(int c=0;c<10;++c) r.c3[M3_3to5[c]]=a.c0*b.c3[c];
    for(int i=0;i<2;++i) for(int q=0;q<6;++q) r.c3[C5_IDX[i][Q3_I[q]+2][Q3_J[q]+2]]=a.c1[i]*b.c2[q];
    for(int q=0;q<3;++q) for(int j=0;j<3;++j) r.c3[C5_IDX[Q2_I[q]][Q2_J[q]][j+2]]=a.c2[q]*b.c1[j];
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(1.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline double fold_d4_5d(TM3_5D& r, const double d4[70]);
static inline void acc_mul_3d_5d_d4(TM3_5D& dst, double dst_d4[70], const TM3_3D& a, const TM3_5D& b) {
    dst.c0 += a.c0*b.c0;
    for(int i=0;i<5;++i) dst.c1[i] += a.c0*b.c1[i];
    for(int i=0;i<3;++i) dst.c1[i+2] += a.c1[i]*b.c0;
    for(int q=0;q<15;++q) dst.c2[q] += a.c0*b.c2[q];
    for(int q=0;q<6;++q) dst.c2[M2_3to5[q]] += a.c2[q]*b.c0;
    for(int i=0;i<3;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) dst.c2[Q5_IDX[i+2][j]] += ai*b.c1[j]; }
    for(int c=0;c<35;++c) dst.c3[c] += a.c0*b.c3[c];
    for(int c=0;c<10;++c) dst.c3[M3_3to5[c]] += a.c3[c]*b.c0;
    for(int i=0;i<3;++i){ const int* ciq=C5_IQ[i+2]; double ai=a.c1[i]; for(int q=0;q<15;++q) dst.c3[ciq[q]] += ai*b.c2[q]; }
    for(int q=0;q<6;++q){ double aq=a.c2[q]; for(int j=0;j<5;++j) dst.c3[C5_Q3_I5[q][j]] += aq*b.c1[j]; }
    for(int i=0;i<3;++i){ const uint8_t* row=D4_5_IC[i+2]; double ai=a.c1[i]; for(int c=0;c<35;++c) dst_d4[row[c]] += ai*b.c3[c]; }
    for(int c=0;c<10;++c){ double ac=a.c3[c]; int c0=C3_I[c]+2,c1=C3_J[c]+2,c2=C3_K[c]+2; for(int j=0;j<5;++j) dst_d4[D4_5_IDX[c0][c1][c2][j]] += ac*b.c1[j]; }
    for(int q1=0;q1<6;++q1){ const uint8_t* row=D4_5_QQ[M2_3to5[q1]]; double aq=a.c2[q1]; for(int q2=0;q2<15;++q2) dst_d4[row[q2]] += aq*b.c2[q2]; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_56=add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_56,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    dst.rlo=sub_dn(dst.rlo,rem); dst.rhi=add_up(dst.rhi,rem);
}
static inline TM3_5D mul_3d_5d(const TM3_3D& a, const TM3_5D& b) {
    TM3_5D r; double d4[70]={};
    acc_mul_3d_5d_d4(r, d4, a, b);
    double rem4 = fold_d4_5d(r, d4);
    r.rlo=sub_dn(r.rlo,rem4); r.rhi=add_up(r.rhi,rem4);
    return r;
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
    TM3_5D r; r.c0=a.c0*b.c0;
    for(int i=0;i<5;++i) r.c1[i]=a.c0*b.c1[i]+a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q]=a.c0*b.c2[q]+a.c2[q]*b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]]+=ai*b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c]=a.c0*b.c3[c]+a.c3[c]*b.c0;
    for(int i=0;i<5;++i){ const int* ciq=C5_IQ[i]; double ai=a.c1[i], bi=b.c1[i]; for(int q=0;q<15;++q) r.c3[ciq[q]]+=ai*b.c2[q]+a.c2[q]*bi; }
    double d4[70]={};
    for(int i=0;i<5;++i){ const uint8_t* row=D4_5_IC[i]; double ai=a.c1[i], bi=b.c1[i]; for(int c=0;c<35;++c) d4[row[c]]+=ai*b.c3[c]+a.c3[c]*bi; }
    for(int q1=0;q1<15;++q1){ const uint8_t* row=D4_5_QQ[q1]; double aq=a.c2[q1]; for(int q2=0;q2<15;++q2) d4[row[q2]]+=aq*b.c2[q2]; }
    double rem4 = fold_d4_5d(r, d4);
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(rem4,add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline TM3_5D sqr5(const TM3_5D& a) {
    TM3_5D r; r.c0=a.c0*a.c0; double two_c0=2.0*a.c0;
    for(int i=0;i<5;++i) r.c1[i]=two_c0*a.c1[i];
    for(int q=0;q<15;++q) r.c2[q]=two_c0*a.c2[q];
    for(int i=0;i<5;++i){
        double ai=a.c1[i]; r.c2[Q5_IDX[i][i]]+=ai*ai; double two_ai=2.0*ai;
        for(int j=i+1;j<5;++j) r.c2[Q5_IDX[i][j]]+=two_ai*a.c1[j];
    }
    for(int c=0;c<35;++c) r.c3[c]=two_c0*a.c3[c];
    for(int i=0;i<5;++i){ const int* ciq=C5_IQ[i]; double two_ai=2.0*a.c1[i]; for(int q=0;q<15;++q) r.c3[ciq[q]]+=two_ai*a.c2[q]; }
    double d4[70]={};
    for(int i=0;i<5;++i){ const uint8_t* row=D4_5_IC[i]; double two_ai=2.0*a.c1[i]; for(int c=0;c<35;++c) d4[row[c]]+=two_ai*a.c3[c]; }
    for(int q1=0;q1<15;++q1){
        const uint8_t* row=D4_5_QQ[q1]; double aq=a.c2[q1]; d4[row[q1]]+=aq*aq; double two_aq=2.0*aq;
        for(int q2=q1+1;q2<15;++q2) d4[row[q2]]+=two_aq*a.c2[q2];
    }
    double rem4 = fold_d4_5d(r, d4);
    double a1=a.b1(),a2=a.b2(),a3=a.b3();
    double hi_ord=add_up(rem4,add_up(mul_up(2.0,mul_up(a2,a3)),mul_up(a3,a3)));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3)));
    double re=add_up(mul_up(2.0e-13,mul_up(at,at)),1.0e-280);
    double rm=a.rmag();
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(2.0,mul_up(rm,at)),mul_up(rm,rm)));
    r.rlo=-rem; r.rhi=rem; return r;
}

static inline TM3_5D mul5_nod4_c(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]] += ai*b.c1[j]; }
    for(int c=0;c<35;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
    for(int i=0;i<5;++i){ const int* ciq=C5_IQ[i]; double ai=a.c1[i], bi=b.c1[i]; for(int q=0;q<15;++q) r.c3[ciq[q]] += ai*b.c2[q] + a.c2[q]*bi; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord = add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)), add_up(mul_up(a2,b2), add_up(mul_up(a2,b3), add_up(mul_up(a3,b2), mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
[[maybe_unused]] static inline TM3_5D mul5_deg2_from5(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    for(int q=0;q<15;++q) r.c2[q] = a.c0*b.c2[q] + a.c2[q]*b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<5;++j) r.c2[Q5_IDX[i][j]] += ai*b.c1[j]; }
    double a0=std::fabs(a.c0), a1=a.b1(), a2=a.b2(), a3=a.b3();
    double b0=std::fabs(b.c0), b1=b.b1(), b2=b.b2(), b3=b.b3();
    double at = add_up(a0, add_up(a1, add_up(a2, a3))), bt = add_up(b0, add_up(b1, add_up(b2, b3)));
    double hi_ord = add_up(mul_up(a0, b3), add_up(mul_up(a1, add_up(b2, b3)), add_up(mul_up(a2, add_up(b1, add_up(b2, b3))), mul_up(a3, bt))));
    double re = add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem = add_up(add_up(hi_ord, re), add_up(mul_up(a.rmag(), bt), add_up(mul_up(at, b.rmag()), mul_up(a.rmag(), b.rmag()))));
    r.rlo = -rem; r.rhi = rem; return r;
}
[[maybe_unused]] static inline TM3_5D mul5_deg1_from5(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
    double a0=std::fabs(a.c0), a1=a.b1(), a2=a.b2(), a3=a.b3();
    double b0=std::fabs(b.c0), b1=b.b1(), b2=b.b2(), b3=b.b3();
    double at = add_up(a0, add_up(a1, add_up(a2, a3))), bt = add_up(b0, add_up(b1, add_up(b2, b3)));
    double hi_ord = add_up(mul_up(a0, add_up(b2, b3)), add_up(mul_up(a1, add_up(b1, add_up(b2, b3))), mul_up(add_up(a2, a3), bt)));
    double re = add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem = add_up(add_up(hi_ord, re), add_up(mul_up(a.rmag(), bt), add_up(mul_up(at, b.rmag()), mul_up(a.rmag(), b.rmag()))));
    r.rlo = -rem; r.rhi = rem; return r;
}
[[maybe_unused]] static inline TM3_5D mul5_deg0_from5(const TM3_5D& a, const TM3_5D& b) {
    TM3_5D r;
    r.c0 = a.c0 * b.c0;
    double a0=std::fabs(a.c0), a1=a.b1(), a2=a.b2(), a3=a.b3();
    double b0=std::fabs(b.c0), b1=b.b1(), b2=b.b2(), b3=b.b3();
    double at = add_up(a0, add_up(a1, add_up(a2, a3))), bt = add_up(b0, add_up(b1, add_up(b2, b3)));
    double hi_ord = add_up(mul_up(a0, add_up(b1, add_up(b2, b3))), mul_up(add_up(a1, add_up(a2, a3)), bt));
    double re = add_up(mul_up(3.0e-13, mul_up(at, bt)), 1.0e-280);
    double rem = add_up(add_up(hi_ord, re), add_up(mul_up(a.rmag(), bt), add_up(mul_up(at, b.rmag()), mul_up(a.rmag(), b.rmag()))));
    r.rlo = -rem; r.rhi = rem; return r;
}

struct TM3_6D {
    double c0, c1[6], c2[21], c3[56], rlo, rhi;
    TM3_6D() : c0(0), rlo(0), rhi(0) { std::memset(c1,0,sizeof(c1)); std::memset(c2,0,sizeof(c2)); std::memset(c3,0,sizeof(c3)); }
    inline double b1() const { double s=0; for(int i=0;i<6;++i) s=add_up(s,std::fabs(c1[i])); return s; }
    inline double b2() const { double s=0; for(int q=0;q<21;++q) s=add_up(s,std::fabs(c2[q])); return s; }
    inline double b3() const { double s=0; for(int c=0;c<56;++c) s=add_up(s,std::fabs(c3[c])); return s; }
    inline double rmag() const { return std::max(std::fabs(rlo),std::fabs(rhi)); }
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
static inline TM3_6D promote5to6(const TM3_5D& a) {
    TM3_6D r; r.c0=a.c0; r.rlo=a.rlo; r.rhi=a.rhi;
    for(int i=0;i<5;++i) r.c1[i]=a.c1[i];
    for(int q=0;q<15;++q) r.c2[M2_5to6[q]]=a.c2[q];
    for(int c=0;c<35;++c) r.c3[M3_5to6[c]]=a.c3[c];
    return r;
}
static inline TM3_6D mul6(const TM3_6D& a, const TM3_6D& b) {
    TM3_6D r; r.c0=a.c0*b.c0;
    for(int i=0;i<6;++i) r.c1[i]=a.c0*b.c1[i]+a.c1[i]*b.c0;
    for(int q=0;q<21;++q) r.c2[q]=a.c0*b.c2[q]+a.c2[q]*b.c0;
    for(int i=0;i<6;++i){ double ai=a.c1[i]; for(int j=0;j<6;++j) r.c2[Q6_IDX[i][j]]+=ai*b.c1[j]; }
    for(int c=0;c<56;++c) r.c3[c]=a.c0*b.c3[c]+a.c3[c]*b.c0;
    for(int i=0;i<6;++i){ const int* ciq=C6_IQ[i]; double ai=a.c1[i], bi=b.c1[i]; for(int q=0;q<21;++q) r.c3[ciq[q]]+=ai*b.c2[q]+a.c2[q]*bi; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double re=add_up(mul_up(2.0e-13,mul_up(at,bt)),1.0e-280);
    double rem=add_up(add_up(hi_ord,re),add_up(mul_up(a.rmag(),bt),add_up(mul_up(at,b.rmag()),mul_up(a.rmag(),b.rmag()))));
    r.rlo=-rem; r.rhi=rem; return r;
}
static inline void acc_mul_5d_6d(TM3_6D& dst, const TM3_5D& a, const TM3_6D& b) {
    dst.c0 += a.c0 * b.c0;
    for(int i=0;i<6;++i) dst.c1[i] += a.c0 * b.c1[i];
    for(int i=0;i<5;++i) dst.c1[i] += a.c1[i] * b.c0;
    for(int q=0;q<21;++q) dst.c2[q] += a.c0 * b.c2[q];
    for(int q=0;q<15;++q) dst.c2[M2_5to6[q]] += a.c2[q] * b.c0;
    for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int j=0;j<6;++j) dst.c2[Q6_IDX[i][j]] += ai * b.c1[j]; }
    for(int c=0;c<56;++c) dst.c3[c] += a.c0 * b.c3[c];
    for(int c=0;c<35;++c) dst.c3[M3_5to6[c]] += a.c3[c] * b.c0;
    for(int i=0;i<5;++i){ const int* ciq=C6_IQ[i]; double ai=a.c1[i]; for(int q=0;q<21;++q) dst.c3[ciq[q]] += ai * b.c2[q]; }
    for(int q=0;q<15;++q){ double aq=a.c2[q]; for(int j=0;j<6;++j) dst.c3[C6_Q5_I6[q][j]] += aq * b.c1[j]; }
    double a1=a.b1(),a2=a.b2(),a3=a.b3(),b1=b.b1(),b2=b.b2(),b3=b.b3();
    double hi_ord=add_up(add_up(mul_up(a1,b3),mul_up(a3,b1)),add_up(mul_up(a2,b2),add_up(mul_up(a2,b3),add_up(mul_up(a3,b2),mul_up(a3,b3)))));
    double at=add_up(std::fabs(a.c0),add_up(a1,add_up(a2,a3))),bt=add_up(std::fabs(b.c0),add_up(b1,add_up(b2,b3)));
    double prod = mul_up(at, bt);
    double dt = add_up(std::fabs(dst.c0), add_up(dst.b1(), add_up(dst.b2(), dst.b3())));
    double re = add_up(mul_up(3.0e-13, add_up(prod, dt)), 1.0e-280);
    double rem = add_up(add_up(hi_ord,re), add_up(mul_up(a.rmag(),bt), add_up(mul_up(at,b.rmag()), mul_up(a.rmag(),b.rmag()))));
    dst.rlo = sub_dn(dst.rlo, rem); dst.rhi = add_up(dst.rhi, rem);
}

// ===========================================================================
// 5. Shared 102c Syzygy-28 Zero-Centered Collar Evaluator (ONLY 2 mul6 calls!)
// ===========================================================================
static inline int pick_recenter_slab_r(double rm) {
    int best = 0; double best_d = 1e300;
    for (int s = 0; s < N_RECENTER_SLABS; ++s) {
        double d = std::fabs(rm - RECENTER_SLABS[s].r0);
        if (d < best_d) { best_d = d; best = s; }
    }
    return best;
}

static TM3_6D eval_102c_poly_collar(
    const TM3_5D uh[3], const TM3_3D R[3][3], const TM3_5D& r_chart, double tau_mid, double tau_hw
) {
    // 1) muP[p][k] = (M6_IV[k] . uh)^p in TM3_5D
    TM3_5D muP[DOD_MAX_ANG_P + 1][6];
    for (int k = 0; k < 6; ++k) {
        TM3_5D acc;
        for (int c = 0; c < 3; ++c) {
            if (M6_IV[k][c].lo != 0.0 || M6_IV[k][c].hi != 0.0)
                acc = add5(acc, scale5_iv(uh[c], Iv(M6_IV[k][c])));
        }
        muP[1][k] = acc;
        muP[2][k] = sqr5(acc);
        for (int p = 3; p <= DOD_MAX_ANG_P; ++p) {
            if (p % 2 == 0) muP[p][k] = sqr5(muP[p/2][k]);
            else muP[p][k] = mul5(muP[p-1][k], acc);
        }
    }
    TM3_5D i6u, i10u;
    for (int k = 0; k < 6; ++k) { i6u = add5(i6u, muP[6][k]); i10u = add5(i10u, muP[10][k]); }
#if DOD_MAX_ANG_P >= 12
    TM3_5D i12u;
    for (int k = 0; k < 6; ++k) i12u = add5(i12u, muP[12][k]);
#endif

    // 2) RM[j][r] = (R @ M6_IV[j])[r] and MP[d][i][j] = (M6_IV[i] . RM[j])^d in TM3_3D
    TM3_3D RM[6][3];
    for (int j = 0; j < 6; ++j) {
        for (int r = 0; r < 3; ++r) {
            TM3_3D acc;
            for (int c = 0; c < 3; ++c) {
                if (M6_IV[j][c].lo != 0.0 || M6_IV[j][c].hi != 0.0)
                    acc = add3(acc, scale3_iv(R[r][c], Iv(M6_IV[j][c])));
            }
            RM[j][r] = acc;
        }
    }
    TM3_3D MP[DOD_MAX_ANG_P + 1][6][6];
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            TM3_3D acc;
            for (int r = 0; r < 3; ++r) {
                if (M6_IV[i][r].lo != 0.0 || M6_IV[i][r].hi != 0.0)
                    acc = add3(acc, scale3_iv(RM[j][r], Iv(M6_IV[i][r])));
            }
            MP[1][i][j] = acc;
            for (int d = 2; d <= DOD_MAX_ANG_P; ++d) {
                if (d % 2 == 0) MP[d][i][j] = mul3(MP[d/2][i][j], MP[d/2][i][j]);
                else MP[d][i][j] = mul3(MP[d-1][i][j], acc);
            }
        }
    }

    // 3) mvP[q][j] = (-uh . RM[j])^q in TM3_5D
    TM3_5D mvP[DOD_MAX_ANG_P + 1][6];
    for (int j = 0; j < 6; ++j) {
        TM3_5D acc = neg5(add5(add5(mul_3d_5d(RM[j][0], uh[0]), mul_3d_5d(RM[j][1], uh[1])), mul_3d_5d(RM[j][2], uh[2])));
        mvP[1][j] = acc;
        mvP[2][j] = sqr5(acc);
        for (int q = 3; q <= DOD_MAX_ANG_P; ++q) {
            if (q % 2 == 0) mvP[q][j] = sqr5(mvP[q/2][j]);
            else mvP[q][j] = mul5(mvP[q-1][j], acc);
        }
    }
    TM3_5D i6v, i10v;
    for (int j = 0; j < 6; ++j) { i6v = add5(i6v, mvP[6][j]); i10v = add5(i10v, mvP[10][j]); }
#if DOD_MAX_ANG_P >= 12
    TM3_5D i12v;
    for (int j = 0; j < 6; ++j) i12v = add5(i12v, mvP[12][j]);
#endif

    // 4) r6 = (1 + tau) * r_chart in TM3_6D, zero-centered at r_m = r6.c0!
    TM3_6D one_p_tau;
    {
        Iv o = iv_add(Iv(1.0), Iv(tau_mid));
        double re = 0.0; fold_coeff(o.lo, o.hi, one_p_tau.c0, re);
        one_p_tau.rlo = -re; one_p_tau.rhi = re;
        one_p_tau.c1[5] = tau_hw;
    }
    TM3_6D r6 = mul6(promote5to6(r_chart), one_p_tau);
    double r_m = r6.c0;
    TM3_6D dr0 = r6;
    dr0.c0 = 0.0;
    double hx = add_up(add_up(dr0.b1(), add_up(dr0.b2(), dr0.b3())), dr0.rmag());

    int s_idx = pick_recenter_slab_r(r_m);
    const SlabRecenterTable& ST = RECENTER_SLABS[s_idx];
    double r0 = ST.r0;
    Iv dm_iv(sub_dn(r_m, r0), sub_up(r_m, r0));
    Iv d_iv(sub_dn(sub_dn(r_m, hx), r0), sub_up(add_up(r_m, hx), r0));
    Iv xmp[MAX_M + 1], xivp[MAX_M + 1];
    xmp[0] = Iv(1.0); xivp[0] = Iv(1.0);
    for (int m = 1; m <= MAX_M; ++m) {
        xmp[m] = iv_mul(xmp[m-1], dm_iv);
        xivp[m] = iv_mul(xivp[m-1], d_iv);
    }
    Iv hx4 = iv_sqr(iv_sqr(Iv(hx)));

    auto eval_rad_derivs = [&](const CertIv* B, Iv& d0, Iv& d1, Iv& d2, Iv& d3, Iv& rem4) {
        d0 = d1 = d2 = d3 = Iv(0.0);
        Iv d4(0.0);
        for (int m = 0; m <= MAX_M; ++m) {
            if (B[m].lo == 0.0 && B[m].hi == 0.0) continue;
            Iv Am(B[m]);
            d0 = iv_add(d0, iv_mul(Am, xmp[m]));
            if (m >= 1) d1 = iv_add(d1, iv_mul(Am, iv_mul(Iv((double)m), xmp[m-1])));
            if (m >= 2) d2 = iv_add(d2, iv_mul(Am, iv_mul(Iv((double)(m*(m-1))/2.0), xmp[m-2])));
            if (m >= 3) d3 = iv_add(d3, iv_mul(Am, iv_mul(Iv((double)(m*(m-1)*(m-2))/6.0), xmp[m-3])));
            if (m >= 4) d4 = iv_add(d4, iv_mul(Am, iv_mul(Iv((double)(m*(m-1)*(m-2)*(m-3))/24.0), xivp[m-4])));
        }
        rem4 = iv_mul(d4, hx4);
        rem4 = Iv(std::min(0.0, rem4.lo), std::max(0.0, rem4.hi));
    };

    TM3_5D A0, A1, A2, A3;
    Iv rem_rad(0.0);
    {
        Iv d0, d1, d2, d3, r4;
        eval_rad_derivs(ST.e_poly[0], d0, d1, d2, d3, r4);
        double re0=0, re1=0, re2=0, re3=0;
        fold_coeff(d0.lo, d0.hi, A0.c0, re0); A0.rlo=-re0; A0.rhi=re0;
        fold_coeff(d1.lo, d1.hi, A1.c0, re1); A1.rlo=-re1; A1.rhi=re1;
        fold_coeff(d2.lo, d2.hi, A2.c0, re2); A2.rlo=-re2; A2.rhi=re2;
        fold_coeff(d3.lo, d3.hi, A3.c0, re3); A3.rlo=-re3; A3.rhi=re3;
        rem_rad = iv_add(rem_rad, r4);
    }
    auto acc_group = [&](const CertIv* B, const TM3_5D& ang) {
        Iv d0, d1, d2, d3, r4;
        eval_rad_derivs(B, d0, d1, d2, d3, r4);
        acc_scaled5_iv(A0, ang, d0);
        acc_scaled5_iv(A1, ang, d1);
        acc_scaled5_iv(A2, ang, d2);
        acc_scaled5_iv(A3, ang, d3);
        rem_rad = iv_add(rem_rad, iv_mul(r4, ang.range()));
    };
    acc_group(ST.e_poly[1], add5(i6u, i6v));
    acc_group(ST.e_poly[2], mul5(i6u, i6v));
    acc_group(ST.e_poly[3], add5(i10u, i10v));
    acc_group(ST.e_poly[4], add5(mul5(i6u, i10v), mul5(i10u, i6v)));
    acc_group(ST.e_poly[5], mul5(i10u, i10v));
#if DOD_MAX_ANG_P >= 12
    acc_group(ST.e_poly[6], add5(i12u, i12v));
    acc_group(ST.e_poly[7], add5(mul5(i6u, i12v), mul5(i12u, i6v)));
    acc_group(ST.e_poly[8], add5(mul5(i10u, i12v), mul5(i12u, i10v)));
    acc_group(ST.e_poly[9], mul5(i12u, i12v));
#endif

    bool has_M[DOD_MAX_ANG_P + 1][DOD_MAX_ANG_P + 1] = {};
    static thread_local TM3_5D M_cache[DOD_MAX_ANG_P + 1][DOD_MAX_ANG_P + 1][6];
    static thread_local double M_cache_d4[DOD_MAX_ANG_P + 1][DOD_MAX_ANG_P + 1][6][70];
    auto get_M = [&](int p, int d, int j) -> const TM3_5D& {
        if (!has_M[p][d]) {
            for (int jj = 0; jj < 6; ++jj) {
                TM3_5D acc;
                double d4[70] = {};
                for (int ii = 0; ii < 6; ++ii) acc_mul_3d_5d_d4(acc, d4, MP[d][ii][jj], muP[p][ii]);
                std::memcpy(M_cache_d4[p][d][jj], d4, sizeof(d4));
                M_cache[p][d][jj] = acc;
            }
            has_M[p][d] = true;
        }
        return M_cache[p][d][j];
    };
    auto compute_S0 = [&](int p, int q, int d) -> TM3_5D {
        if (p == 0 && q == 0) {
            TM3_3D acc; for(int i=0;i<6;++i) for(int j=0;j<6;++j) acc = add3(acc, MP[d][i][j]);
            return promote3to5(acc);
        }
        if (p == 0) {
            TM3_5D acc;
            for(int j=0;j<6;++j){ TM3_3D col; for(int i=0;i<6;++i) col=add3(col,MP[d][i][j]); acc=add5(acc,mul_3d_5d(col,mvP[q][j])); }
            return acc;
        }
        TM3_5D acc;
        for(int i=0;i<6;++i){ TM3_3D row; for(int j=0;j<6;++j) row=add3(row,MP[d][i][j]); acc=add5(acc,mul_3d_5d(row,muP[p][i])); }
        return acc;
    };

    // Distributive q-grouped contraction for ALL p>0 && q>0 Stein groups:
    // Accumulates FULL TM3_5D W0..W3 BEFORE multiplying by mvP[q][j] so (p,d) cancel 100% first!
    bool has_q[DOD_MAX_ANG_P + 1] = {};
    static thread_local TM3_5D W0[DOD_MAX_ANG_P + 1][6], W1[DOD_MAX_ANG_P + 1][6], W2[DOD_MAX_ANG_P + 1][6], W3[DOD_MAX_ANG_P + 1][6];
    static thread_local double W0_d4[DOD_MAX_ANG_P + 1][6][70], W1_d4[DOD_MAX_ANG_P + 1][6][70];
    static thread_local double W2_d4[DOD_MAX_ANG_P + 1][6][70], W3_d4[DOD_MAX_ANG_P + 1][6][70];
    Iv mv_rng[DOD_MAX_ANG_P + 1][6];
    for (int q=1; q<=DOD_MAX_ANG_P; ++q) for (int j=0; j<6; ++j) mv_rng[q][j] = mvP[q][j].range();
    auto ensure_q = [&](int q) {
        if (!has_q[q]) {
            for (int j=0; j<6; ++j) {
                W0[q][j] = TM3_5D(); W1[q][j] = TM3_5D(); W2[q][j] = TM3_5D(); W3[q][j] = TM3_5D();
                std::memset(W0_d4[q][j], 0, sizeof(W0_d4[q][j]));
                std::memset(W1_d4[q][j], 0, sizeof(W1_d4[q][j]));
                std::memset(W2_d4[q][j], 0, sizeof(W2_d4[q][j]));
                std::memset(W3_d4[q][j], 0, sizeof(W3_d4[q][j]));
            }
            has_q[q] = true;
        }
    };

    for (int g = 0; g < N_STEIN_GROUPS; ++g) {
        const SteinGroup& G = STEIN_GROUPS[g];
        if (G.p == 0 || G.q == 0) {
            TM3_5D S = compute_S0(G.p, G.q, G.d);
            if (G.is_pair) S = add5(S, compute_S0(G.q, G.p, G.d));
            acc_group(ST.s_poly[g], S);
            continue;
        }
        Iv d0, d1, d2, d3, r4;
        eval_rad_derivs(ST.s_poly[g], d0, d1, d2, d3, r4);
        auto iv_mid_err = [](Iv s, double& sm, double& se, double& sa) {
            sm = 0.5 * (s.lo + s.hi);
            se = std::max(sub_up(s.hi, sm), sub_up(sm, s.lo)); if (se < 0.0) se = 0.0;
            sa = iv_abs_up(s);
        };
        double d0m, d0e, d0a, d1m, d1e, d1a, d2m, d2e, d2a, d3m, d3e, d3a;
        iv_mid_err(d0, d0m, d0e, d0a); iv_mid_err(d1, d1m, d1e, d1a);
        iv_mid_err(d2, d2m, d2e, d2a); iv_mid_err(d3, d3m, d3e, d3a);
        auto add_dir = [&](int p, int q, int d) {
            ensure_q(q);
            Iv s_rng(0.0);
            for (int j = 0; j < 6; ++j) {
                const TM3_5D& Mj = get_M(p, d, j);
                const double* md4 = M_cache_d4[p][d][j];
                double d4_l1 = 0.0;
                for (int id = 0; id < 70; ++id) {
                    double v = md4[id];
                    W0_d4[q][j][id] += d0m * v;
                    W1_d4[q][j][id] += d1m * v;
                    W2_d4[q][j][id] += d2m * v;
                    W3_d4[q][j][id] += d3m * v;
                    d4_l1 = add_up(d4_l1, std::fabs(v));
                }
                acc_scaled5_iv(W0[q][j], Mj, d0);
                double re0 = add_up(mul_up(d0e, d4_l1), mul_up(2.0e-13, mul_up(d0a, d4_l1)));
                W0[q][j].rlo = sub_dn(W0[q][j].rlo, re0); W0[q][j].rhi = add_up(W0[q][j].rhi, re0);
                acc_scaled5_iv(W1[q][j], Mj, d1);
                double re1 = add_up(mul_up(d1e, d4_l1), mul_up(2.0e-13, mul_up(d1a, d4_l1)));
                W1[q][j].rlo = sub_dn(W1[q][j].rlo, re1); W1[q][j].rhi = add_up(W1[q][j].rhi, re1);
                acc_scaled5_iv(W2[q][j], Mj, d2);
                double re2 = add_up(mul_up(d2e, d4_l1), mul_up(2.0e-13, mul_up(d2a, d4_l1)));
                W2[q][j].rlo = sub_dn(W2[q][j].rlo, re2); W2[q][j].rhi = add_up(W2[q][j].rhi, re2);
                acc_scaled5_iv(W3[q][j], Mj, d3);
                double re3 = add_up(mul_up(d3e, d4_l1), mul_up(2.0e-13, mul_up(d3a, d4_l1)));
                W3[q][j].rlo = sub_dn(W3[q][j].rlo, re3); W3[q][j].rhi = add_up(W3[q][j].rhi, re3);
                Iv mr = Mj.range();
                mr = Iv(sub_dn(mr.lo, d4_l1), add_up(mr.hi, d4_l1));
                s_rng = iv_add(s_rng, iv_mul(mr, mv_rng[q][j]));
            }
            rem_rad = iv_add(rem_rad, iv_mul(r4, s_rng));
        };
        add_dir(G.p, G.q, G.d);
        if (G.is_pair) add_dir(G.q, G.p, G.d);
    }

    double A0_d4[70] = {};
    double A0_d4_l1 = 0.0;
    for (int q=1; q<=DOD_MAX_ANG_P; ++q) {
        if (!has_q[q]) continue;
        for (int j=0; j<6; ++j) {
            double r4w0 = fold_d4_5d(W0[q][j], W0_d4[q][j]);
            W0[q][j].rlo = sub_dn(W0[q][j].rlo, r4w0); W0[q][j].rhi = add_up(W0[q][j].rhi, r4w0);
            double r4w1 = fold_d4_5d(W1[q][j], W1_d4[q][j]);
            W1[q][j].rlo = sub_dn(W1[q][j].rlo, r4w1); W1[q][j].rhi = add_up(W1[q][j].rhi, r4w1);
            double r4w2 = fold_d4_5d(W2[q][j], W2_d4[q][j]);
            W2[q][j].rlo = sub_dn(W2[q][j].rlo, r4w2); W2[q][j].rhi = add_up(W2[q][j].rhi, r4w2);
            double r4w3 = fold_d4_5d(W3[q][j], W3_d4[q][j]);
            W3[q][j].rlo = sub_dn(W3[q][j].rlo, r4w3); W3[q][j].rhi = add_up(W3[q][j].rhi, r4w3);
            const TM3_5D& a = W0[q][j]; const TM3_5D& b = mvP[q][j];
            TM3_5D r;
            r.c0 = a.c0 * b.c0;
            for(int i=0;i<5;++i) r.c1[i] = a.c0*b.c1[i] + a.c1[i]*b.c0;
            for(int qq=0;qq<15;++qq) r.c2[qq] = a.c0*b.c2[qq] + a.c2[qq]*b.c0;
            for(int i=0;i<5;++i){ double ai=a.c1[i]; for(int jj=0;jj<5;++jj) r.c2[Q5_IDX[i][jj]] += ai*b.c1[jj]; }
            for(int c=0;c<35;++c) r.c3[c] = a.c0*b.c3[c] + a.c3[c]*b.c0;
            for(int i=0;i<5;++i){ const int* ciq=C5_IQ[i]; double ai=a.c1[i], bi=b.c1[i]; for(int qq=0;qq<15;++qq) r.c3[ciq[qq]] += ai*b.c2[qq] + a.c2[qq]*bi; }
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
            A1 = add5(A1, mul5_nod4_c(W1[q][j], mvP[q][j]));
            A2 = add5(A2, mul5_nod4_c(W2[q][j], mvP[q][j]));
            A3 = add5(A3, mul5_nod4_c(W3[q][j], mvP[q][j]));
        }
    }
    double r4_A0 = add_up(fold_d4_5d(A0, A0_d4), mul_up(3.0e-13, A0_d4_l1));
    A0.rlo = sub_dn(A0.rlo, r4_A0); A0.rhi = add_up(A0.rhi, r4_A0);

    TM3_6D dr0_2 = mul6(dr0, dr0);
    TM3_6D dr0_3 = mul6(dr0_2, dr0);
    TM3_6D P = promote5to6(A0);
    acc_mul_5d_6d(P, A1, dr0);
    acc_mul_5d_6d(P, A2, dr0_2);
    acc_mul_5d_6d(P, A3, dr0_3);
    P.rlo = add_dn(P.rlo, rem_rad.lo);
    P.rhi = add_up(P.rhi, rem_rad.hi);
    return P;
}

// ===========================================================================
// 6. Fast Exact FE_UPWARD Non-Active-Facet Pruner for Regular Dodecahedron D
//    Prunes box if r_chart.lo > 2*R_OUT OR any separating plane proves r_other.hi < r_chart.lo!
// ===========================================================================
static inline double dod_support_hi(const Iv w[3]) {
    double h = 0.0;
    for (int v = 0; v < 10; ++v) {
        Iv dt(0.0);
        for (int c = 0; c < 3; ++c) {
            if (V10_IV[v][c].lo != 0.0 || V10_IV[v][c].hi != 0.0)
                dt = iv_add(dt, iv_mul(Iv(V10_IV[v][c]), w[c]));
        }
        h = std::max(h, iv_abs_up(dt));
    }
    return h;
}
static inline double dod_support_mid(const double w[3]) {
    double h = 0.0;
    for (int v = 0; v < 10; ++v) {
        double dt = std::fabs(V10_MID[v][0]*w[0] + V10_MID[v][1]*w[1] + V10_MID[v][2]*w[2]);
        if (dt > h) h = dt;
    }
    return h;
}

static bool other_facet_strictly_dominates(const Iv u[3], const Iv R[3][3], Iv r_chart_iv) {
    if (r_chart_iv.lo > R_OUT_2_HI) return true; // Exact: D + RD subset B(0, 2*R_OUT)!

    // 1) All 6 antipodal face-normal pairs of D: w = +-M6[k], h_D(w) = 1
    for (int k = 0; k < 6; ++k) {
        Iv dot(0.0);
        for (int c = 0; c < 3; ++c)
            if (M6_IV[k][c].lo != 0.0 || M6_IV[k][c].hi != 0.0)
                dot = iv_add(dot, iv_mul(Iv(M6_IV[k][c]), u[c]));
        double d_lo = (dot.lo > 0.0) ? dot.lo : ((dot.hi < 0.0) ? -dot.hi : 0.0);
        if (d_lo > 0.0) {
            Iv rtw[3];
            for (int j = 0; j < 3; ++j) {
                Iv acc(0.0);
                for (int i = 0; i < 3; ++i)
                    if (M6_IV[k][i].lo != 0.0 || M6_IV[k][i].hi != 0.0)
                        acc = iv_add(acc, iv_mul(R[i][j], Iv(M6_IV[k][i])));
                rtw[j] = acc;
            }
            double h2_hi = dod_support_hi(rtw);
            double r_hi = div_up(add_up(1.0, h2_hi), d_lo);
            if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo) return true;
        }
    }
    // 2) All 6 antipodal face-normal pairs of RD: w = +-R M6[k], h_{RD}(w) = 1
    for (int k = 0; k < 6; ++k) {
        Iv Rm[3];
        for (int i = 0; i < 3; ++i) {
            Iv acc(0.0);
            for (int j = 0; j < 3; ++j)
                if (M6_IV[k][j].lo != 0.0 || M6_IV[k][j].hi != 0.0)
                    acc = iv_add(acc, iv_mul(R[i][j], Iv(M6_IV[k][j])));
            Rm[i] = acc;
        }
        Iv dot(0.0);
        for (int i = 0; i < 3; ++i) dot = iv_add(dot, iv_mul(Rm[i], u[i]));
        double d_lo = (dot.lo > 0.0) ? dot.lo : ((dot.hi < 0.0) ? -dot.hi : 0.0);
        if (d_lo > 0.0) {
            double h1_hi = dod_support_hi(Rm);
            double r_hi = div_up(add_up(h1_hi, 1.0), d_lo);
            if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo) return true;
        }
    }
    // 3) Midpoint-selected tightest E-E axis (verified strictly in FE_UPWARD Iv!)
    double um[3] = {0.5*(u[0].lo+u[0].hi), 0.5*(u[1].lo+u[1].hi), 0.5*(u[2].lo+u[2].hi)};
    double Rm[3][3];
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) Rm[i][j] = 0.5*(R[i][j].lo+R[i][j].hi);
    double RE_m[15][3];
    for (int b=0;b<15;++b) {
        for (int i=0;i<3;++i) RE_m[b][i] = Rm[i][0]*E15_MID[b][0] + Rm[i][1]*E15_MID[b][1] + Rm[i][2]*E15_MID[b][2];
    }
    double r_mid_target = 0.5 * (r_chart_iv.lo + r_chart_iv.hi);
    int best_a = -1, best_b = -1; double best_rm = r_mid_target;
    for (int a = 0; a < 15; ++a) {
        const double* ea = E15_MID[a];
        for (int b = 0; b < 15; ++b) {
            const double* eb = RE_m[b];
            double wm[3] = { ea[1]*eb[2] - ea[2]*eb[1], ea[2]*eb[0] - ea[0]*eb[2], ea[0]*eb[1] - ea[1]*eb[0] };
            double d = std::fabs(um[0]*wm[0] + um[1]*wm[1] + um[2]*wm[2]);
            if (d < 1e-9) continue;
            double h1 = dod_support_mid(wm);
            double rtw[3] = {
                Rm[0][0]*wm[0] + Rm[1][0]*wm[1] + Rm[2][0]*wm[2],
                Rm[0][1]*wm[0] + Rm[1][1]*wm[1] + Rm[2][1]*wm[2],
                Rm[0][2]*wm[0] + Rm[1][2]*wm[1] + Rm[2][2]*wm[2]
            };
            double h2 = dod_support_mid(rtw);
            double rm = (h1 + h2) / d;
            if (rm < best_rm) { best_rm = rm; best_a = a; best_b = b; }
        }
    }
    if (best_a >= 0) {
        Iv reb[3];
        for (int i = 0; i < 3; ++i) {
            Iv acc(0.0);
            for (int j = 0; j < 3; ++j)
                if (E15_IV[best_b][j].lo != 0.0 || E15_IV[best_b][j].hi != 0.0)
                    acc = iv_add(acc, iv_mul(R[i][j], Iv(E15_IV[best_b][j])));
            reb[i] = acc;
        }
        Iv w[3] = {
            iv_sub(iv_mul(Iv(E15_IV[best_a][1]), reb[2]), iv_mul(Iv(E15_IV[best_a][2]), reb[1])),
            iv_sub(iv_mul(Iv(E15_IV[best_a][2]), reb[0]), iv_mul(Iv(E15_IV[best_a][0]), reb[2])),
            iv_sub(iv_mul(Iv(E15_IV[best_a][0]), reb[1]), iv_mul(Iv(E15_IV[best_a][1]), reb[0]))
        };
        Iv dot(0.0);
        for (int i = 0; i < 3; ++i) dot = iv_add(dot, iv_mul(w[i], u[i]));
        double d_lo = (dot.lo > 0.0) ? dot.lo : ((dot.hi < 0.0) ? -dot.hi : 0.0);
        if (d_lo > 0.0) {
            double h1_hi = dod_support_hi(w);
            Iv rtw[3];
            for (int j = 0; j < 3; ++j) {
                Iv acc(0.0);
                for (int i = 0; i < 3; ++i) acc = iv_add(acc, iv_mul(R[i][j], w[i]));
                rtw[j] = acc;
            }
            double h2_hi = dod_support_hi(rtw);
            double r_hi = div_up(add_up(h1_hi, h2_hi), d_lo);
            if (std::isfinite(r_hi) && r_hi < r_chart_iv.lo) return true;
        }
    }
    return false;
}

// ===========================================================================
// 7. Pure-Algebraic Chart_FV and Chart_EE Builders for 102c (ZERO sin/cos!)
// ===========================================================================
struct Box6 { double lo[6], hi[6]; };

static bool eval_chart_fv(const Box6& B, TM3_6D& out_P, bool& pruned) {
    pruned = false;
    // Exact domain: ua^2 + ub^2 <= R2_DISK_HI = 14 - 6*sqrt(5), 0 <= q <= p <= 1
    double ua_min = (B.lo[0] > 0.0) ? B.lo[0] : ((B.hi[0] < 0.0) ? -B.hi[0] : 0.0);
    double ub_min = (B.lo[1] > 0.0) ? B.lo[1] : ((B.hi[1] < 0.0) ? -B.hi[1] : 0.0);
    if (add_dn(mul_dn(ua_min, ua_min), mul_dn(ub_min, ub_min)) > R2_DISK_HI) { pruned = true; return true; }
    if (B.lo[3] > B.hi[2]) { pruned = true; return true; } // q > p everywhere!

    double mid[6], hw[6];
    for (int d = 0; d < 6; ++d) {
        mid[d] = 0.5 * (B.lo[d] + B.hi[d]);
        double h1 = sub_up(B.hi[d], mid[d]), h2 = sub_up(mid[d], B.lo[d]);
        hw[d] = (h1 > h2) ? h1 : h2;
    }

    // 2D u(ua, ub) = (Q0_FV[:,0] + ua*Q0_FV[:,1] + ub*Q0_FV[:,2]) / sqrt(1 + ua^2 + ub^2)
    TM3_2D ua = TM3_2D::var(mid[0], hw[0], 0), ub = TM3_2D::var(mid[1], hw[1], 1);
    TM3_2D one2; one2.c0 = 1.0;
    TM3_2D s2u = add2(one2, add2(mul2(ua, ua), mul2(ub, ub)));
    TM3_2D inv_su = inv_sqrt2(s2u);
    TM3_2D su = mul2(s2u, inv_su);
    TM3_2D u2[3];
    for (int i = 0; i < 3; ++i) {
        TM3_2D num;
        double re = 0.0; fold_coeff(Q0_FV_IV[i][0].lo, Q0_FV_IV[i][0].hi, num.c0, re);
        num.rlo = -re; num.rhi = re;
        if (Q0_FV_IV[i][1].lo != 0.0 || Q0_FV_IV[i][1].hi != 0.0) num = add2(num, scale2_iv(ua, Iv(Q0_FV_IV[i][1])));
        if (Q0_FV_IV[i][2].lo != 0.0 || Q0_FV_IV[i][2].hi != 0.0) num = add2(num, scale2_iv(ub, Iv(Q0_FV_IV[i][2])));
        u2[i] = mul2(num, inv_su);
    }

    // 3D w2_local(p, q) = (L0 + p*L1 + q*L2) / sqrt(1 + p^2 + q^2 + (2/sqrt(5))*(p + q + p*q))
    TM3_3D p = TM3_3D::var(mid[2], hw[2], 0), q = TM3_3D::var(mid[3], hw[3], 1), tp = TM3_3D::var(mid[4], hw[4], 2);
    TM3_3D one3 = TM3_3D::con(1.0);
    TM3_3D p_p_q = add3(p, q);
    TM3_3D nrm2 = add3(one3, add3(add3(mul3(p, p), mul3(q, q)), scale3_iv(add3(p_p_q, mul3(p, q)), Iv(TWO_OVER_S5_IV))));
    TM3_3D inv_nrm = inv_sqrt3(nrm2);

    TM3_3D wl[3];
    for (int c = 0; c < 3; ++c) {
        TM3_3D acc = TM3_3D::con_iv(Iv(LK_FV_IV[0][c]));
        if (LK_FV_IV[1][c].lo != 0.0 || LK_FV_IV[1][c].hi != 0.0) acc = add3(acc, scale3_iv(p, Iv(LK_FV_IV[1][c])));
        if (LK_FV_IV[2][c].lo != 0.0 || LK_FV_IV[2][c].hi != 0.0) acc = add3(acc, scale3_iv(q, Iv(LK_FV_IV[2][c])));
        wl[c] = mul3(acc, inv_nrm);
    }
    // Parallel-transport SO(3) matrix A_loc mapping e1 -> wl (wl[0] >= 0.7946 => 1 + wl[0] >= 1.7946!)
    TM3_3D v1 = wl[0], v2 = wl[1], v3 = wl[2];
    TM3_3D id_v = inv3(add3(one3, v1));
    TM3_3D v22 = mul3(mul3(v2, v2), id_v), v23 = mul3(mul3(v2, v3), id_v), v33 = mul3(mul3(v3, v3), id_v);
    TM3_3D A_loc_T[3][3] = {
        { v1,        v2,               v3 },
        { neg3(v2),  sub3(one3, v22),  neg3(v23) },
        { neg3(v3),  neg3(v23),        sub3(one3, v33) }
    };
    // A = U0_V0 @ A_loc => A^T = A_loc^T @ U0_V0^T
    TM3_3D AT[3][3];
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) {
        TM3_3D acc;
        for (int k = 0; k < 3; ++k) acc = add3(acc, scale3_iv(A_loc_T[i][k], Iv(U0_V0_IV[j][k])));
        AT[i][j] = acc;
    }
    // rot_x(-psi) with tp = tan(psi/2): c = (1-tp^2)/(1+tp^2), s = 2*tp/(1+tp^2)
    TM3_3D tps = mul3(tp, tp);
    TM3_3D id_p = inv3(add3(one3, tps));
    TM3_3D cp = mul3(sub3(one3, tps), id_p), sp = mul3(scale3_exact(tp, 2.0), id_p);
    TM3_3D M[3][3];
    for (int j = 0; j < 3; ++j) {
        M[0][j] = AT[0][j];
        M[1][j] = add3(mul3(cp, AT[1][j]), mul3(sp, AT[2][j]));
        M[2][j] = add3(mul3(neg3(sp), AT[1][j]), mul3(cp, AT[2][j]));
    }
    // R = Q0_FV @ M
    TM3_3D R[3][3];
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) {
        TM3_3D acc;
        for (int k = 0; k < 3; ++k)
            if (Q0_FV_IV[i][k].lo != 0.0 || Q0_FV_IV[i][k].hi != 0.0)
                acc = add3(acc, scale3_iv(M[k][j], Iv(Q0_FV_IV[i][k])));
        R[i][j] = acc;
    }

    // r_FV = (1 + (1 + p + q) * inv_nrm) * su
    TM3_3D h_fv = add3(one3, mul3(add3(one3, p_p_q), inv_nrm));
    TM3_5D r_fv = mul_2d_3d(su, h_fv);

    Iv u_iv[3] = { u2[0].range(), u2[1].range(), u2[2].range() };
    Iv R_iv[3][3];
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) R_iv[i][j] = R[i][j].range();
    if (other_facet_strictly_dominates(u_iv, R_iv, r_fv.range())) { pruned = true; return true; }

    TM3_5D uh5[3] = { promote2to5(u2[0]), promote2to5(u2[1]), promote2to5(u2[2]) };
    out_P = eval_102c_poly_collar(uh5, R, r_fv, mid[5], hw[5]);
    return true;
}

static bool eval_chart_ee(const Box6& B, int cos_sign, TM3_6D& out_P, bool& pruned) {
    pruned = false;
    // Exact domain: ua^2 + ub^2 <= R2_DISK_HI, 0 <= s_a <= s_p <= INV_PHI_HI_C
    double ua_min = (B.lo[0] > 0.0) ? B.lo[0] : ((B.hi[0] < 0.0) ? -B.hi[0] : 0.0);
    double ub_min = (B.lo[1] > 0.0) ? B.lo[1] : ((B.hi[1] < 0.0) ? -B.hi[1] : 0.0);
    if (add_dn(mul_dn(ua_min, ua_min), mul_dn(ub_min, ub_min)) > R2_DISK_HI) { pruned = true; return true; }
    if (B.lo[2] > B.hi[4]) { pruned = true; return true; } // s_a > s_p everywhere!

    double mid[6], hw[6];
    for (int d = 0; d < 6; ++d) {
        mid[d] = 0.5 * (B.lo[d] + B.hi[d]);
        double h1 = sub_up(B.hi[d], mid[d]), h2 = sub_up(mid[d], B.lo[d]);
        hw[d] = (h1 > h2) ? h1 : h2;
    }

    TM3_2D ua = TM3_2D::var(mid[0], hw[0], 0), ub = TM3_2D::var(mid[1], hw[1], 1);
    TM3_2D one2; one2.c0 = 1.0;
    TM3_2D s2u = add2(one2, add2(mul2(ua, ua), mul2(ub, ub)));
    TM3_2D inv_su = inv_sqrt2(s2u);
    TM3_2D su = mul2(s2u, inv_su);

    TM3_3D sa_v = TM3_3D::var(mid[2], hw[2], 0), tt_v = TM3_3D::var(mid[3], hw[3], 1), sp_v = TM3_3D::var(mid[4], hw[4], 2);
    TM3_3D one3 = TM3_3D::con(1.0);
    TM3_3D ca = inv_sqrt3(add3(one3, mul3(sa_v, sa_v)));
    TM3_3D sa = mul3(sa_v, ca);
    TM3_3D cp = inv_sqrt3(add3(one3, mul3(sp_v, sp_v)));
    TM3_3D sp = mul3(sp_v, cp);
    TM3_3D tts = mul3(tt_v, tt_v);
    TM3_3D id_t = inv3(add3(one3, tts));
    TM3_3D ct = mul3(sub3(one3, tts), id_t);
    if (cos_sign < 0) ct = neg3(ct);
    TM3_3D st = mul3(scale3_exact(tt_v, 2.0), id_t);

    // Since B0_EE == I_3 for 102c: R = rot_x(alpha) @ rot_z(theta) @ rot_x(phi) DIRECTLY!
    TM3_3D ZP[3][3] = {
        { ct,             neg3(mul3(st, cp)), mul3(st, sp) },
        { st,             mul3(ct, cp),       neg3(mul3(ct, sp)) },
        { TM3_3D::con(0), sp,                 cp }
    };
    TM3_3D R[3][3];
    for (int j = 0; j < 3; ++j) {
        R[0][j] = ZP[0][j];
        R[1][j] = sub3(mul3(ca, ZP[1][j]), mul3(sa, ZP[2][j]));
        R[2][j] = add3(mul3(sa, ZP[1][j]), mul3(ca, ZP[2][j]));
    }

    // u = (ua, ub*ca - sa, ub*sa + ca) * inv_su (ZERO frame multiplies since B0_EE = I_3!)
    TM3_2D ua_is = mul2(ua, inv_su), ub_is = mul2(ub, inv_su);
    TM3_5D uh5[3] = {
        promote2to5(ua_is),
        sub5(mul_2d_3d(ub_is, ca), mul_2d_3d(inv_su, sa)),
        add5(mul_2d_3d(ub_is, sa), mul_2d_3d(inv_su, ca))
    };

    // r_EE = sqrt(1 + 1/phi^2) * (ca + cp) * su
    TM3_3D h_ee = scale3_iv(add3(ca, cp), Iv(SQRT_1_INVPHI2_IV));
    TM3_5D r_ee = mul_2d_3d(su, h_ee);

    Iv u_iv[3] = { uh5[0].range(), uh5[1].range(), uh5[2].range() };
    Iv R_iv[3][3];
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) R_iv[i][j] = R[i][j].range();
    if (other_facet_strictly_dominates(u_iv, R_iv, r_ee.range())) { pruned = true; return true; }

    out_P = eval_102c_poly_collar(uh5, R, r_ee, mid[5], hw[5]);
    return true;
}

// ===========================================================================
// 8. Independent Scalar Evaluator & Built-In Soundness Audit (FV + EE_pos + EE_neg)
// ===========================================================================
static double eval_P_scalar_102c(const double u[3], const double R[3][3], double r) {
    double s = DOD_SA_SQ * r * r;
    double sp[MAX_KT + 1]; sp[0] = 1.0;
    for (int k = 1; k <= MAX_KT; ++k) sp[k] = sp[k-1] * s;
    double mu[6], mv[6], M[6][6];
    for (int i = 0; i < 6; ++i) mu[i] = M6_MID[i][0]*u[0] + M6_MID[i][1]*u[1] + M6_MID[i][2]*u[2];
    for (int j = 0; j < 6; ++j) {
        double rm[3] = {
            R[0][0]*M6_MID[j][0] + R[0][1]*M6_MID[j][1] + R[0][2]*M6_MID[j][2],
            R[1][0]*M6_MID[j][0] + R[1][1]*M6_MID[j][1] + R[1][2]*M6_MID[j][2],
            R[2][0]*M6_MID[j][0] + R[2][1]*M6_MID[j][1] + R[2][2]*M6_MID[j][2]
        };
        mv[j] = -(u[0]*rm[0] + u[1]*rm[1] + u[2]*rm[2]);
        for (int i = 0; i < 6; ++i) M[i][j] = M6_MID[i][0]*rm[0] + M6_MID[i][1]*rm[1] + M6_MID[i][2]*rm[2];
    }
    double muP[DOD_MAX_ANG_P+1][6], mvP[DOD_MAX_ANG_P+1][6], MP[DOD_MAX_ANG_P+1][6][6];
    for (int i = 0; i < 6; ++i) {
        muP[0][i] = 1.0; mvP[0][i] = 1.0;
        for (int p = 1; p <= DOD_MAX_ANG_P; ++p) { muP[p][i] = muP[p-1][i]*mu[i]; mvP[p][i] = mvP[p-1][i]*mv[i]; }
        for (int j = 0; j < 6; ++j) { MP[0][i][j] = 1.0; for (int d = 1; d <= DOD_MAX_ANG_P; ++d) MP[d][i][j] = MP[d-1][i][j]*M[i][j]; }
    }
    double i6u=0, i6v=0, i10u=0, i10v=0;
#if DOD_MAX_ANG_P >= 12
    double i12u=0, i12v=0;
#endif
    for (int k = 0; k < 6; ++k) {
        i6u += muP[6][k]; i6v += mvP[6][k]; i10u += muP[10][k]; i10v += mvP[10][k];
#if DOD_MAX_ANG_P >= 12
        i12u += muP[12][k]; i12v += mvP[12][k];
#endif
    }
    auto rad = [&](const CertIv* C, int k0, int k1) {
        double acc = 0.0;
        for (int k = k0; k <= k1; ++k) acc += 0.5*(C[k].lo + C[k].hi) * sp[k];
        return acc;
    };
    double P = rad(C_RAD, 0, MAX_KT)
             + (i6u + i6v) * rad(C_AI6, 0, MAX_KT)
             + (i6u * i6v) * rad(C_P66, 0, MAX_KT)
             + (i10u + i10v) * rad(C_BI10, 0, MAX_KT)
             + (i6u * i10v + i10u * i6v) * rad(C_P610, 0, MAX_KT)
             + (i10u * i10v) * rad(C_P1010, 0, MAX_KT);
#if DOD_MAX_ANG_P >= 12
    P += (i12u + i12v) * rad(C_CI12, 0, MAX_KT)
       + (i6u * i12v + i12u * i6v) * rad(C_P612, 0, MAX_KT)
       + (i10u * i12v + i12u * i10v) * rad(C_P1012, 0, MAX_KT)
       + (i12u * i12v) * rad(C_P1212, 0, MAX_KT);
#endif
    for (int g = 0; g < N_STEIN_GROUPS; ++g) {
        const SteinGroup& G = STEIN_GROUPS[g];
        double s1 = 0.0, s2 = 0.0;
        for (int i = 0; i < 6; ++i) for (int j = 0; j < 6; ++j) {
            s1 += muP[G.p][i] * mvP[G.q][j] * MP[G.d][i][j];
            if (G.is_pair) s2 += muP[G.q][i] * mvP[G.p][j] * MP[G.d][i][j];
        }
        P += (s1 + s2) * rad(G.c, G.min_kt, G.max_kt);
    }
    return P;
}

static bool run_collar_tm_mutation_guards() {
    start_tm();
    // Guard E1: fold_d4_5d soundness on pure degree-2 products (product is degree 4!)
    {
        TM3_5D a, b;
        a.c2[Q5_IDX[0][0]] = 1.0; a.c2[Q5_IDX[1][1]] = 1.0; a.c2[Q5_IDX[2][2]] = 1.0;
        a.c2[Q5_IDX[0][3]] = 0.5; a.c2[Q5_IDX[1][4]] = -0.5;
        b.c2[Q5_IDX[0][0]] = 1.0; b.c2[Q5_IDX[2][2]] = 1.0; b.c2[Q5_IDX[4][4]] = 1.0;
        b.c2[Q5_IDX[0][1]] = 0.5;
        TM3_5D p = mul5(a, b);
        Iv rng = p.range();
        if (!(rng.lo <= 14.0 && 14.0 <= rng.hi && rng.lo <= 1.0 && 1.0 <= rng.hi)) {
            std::fprintf(stderr, "COLLAR TM GUARD E1 FAIL (mul5/fold_d4_5d): [%.6e, %.6e]\n", rng.lo, rng.hi);
            return false;
        }
        TM3_5D s = sqr5(a);
        Iv srng = s.range();
        if (!(srng.lo <= 16.0 && 16.0 <= srng.hi)) {
            std::fprintf(stderr, "COLLAR TM GUARD E1b FAIL (sqr5/fold_d4_5d): [%.6e, %.6e]\n", srng.lo, srng.hi);
            return false;
        }
    }
    // Guard M1: inv_sqrt2 Lagrange 4th-order remainder on wide box x in [0.5, 1.5]
    {
        TM3_2D x = TM3_2D::var(1.0, 0.5, 0);
        TM3_2D y = inv_sqrt2(x);
        Iv yr = y.range();
        double exact_hi = std::sqrt(2.0);
        if (!(yr.lo <= exact_hi && exact_hi <= yr.hi)) {
            std::fprintf(stderr, "COLLAR TM GUARD M1 FAIL (inv_sqrt2 remainder): [%.12f, %.12f]\n", yr.lo, yr.hi);
            return false;
        }
    }
    // Guard M2: mul5, mul3, mul2 hi_ord truncation remainder on pure cubic product x0^3 * x0^3 = x0^6
    {
        TM3_5D a, b;
        a.c3[C5_IDX[0][0][0]] = 1.0;
        b.c3[C5_IDX[0][0][0]] = 1.0;
        TM3_5D p = mul5(a, b);
        Iv rng = p.range();
        if (!(rng.lo <= 1.0 && 1.0 <= rng.hi)) {
            std::fprintf(stderr, "COLLAR TM GUARD M2 FAIL (mul5 hi_ord): [%.6e, %.6e]\n", rng.lo, rng.hi);
            return false;
        }
        TM3_2D a2, b2; a2.c3[0] = 1.0; b2.c3[0] = 1.0;
        Iv r2 = mul2(a2, b2).range();
        if (!(r2.lo <= 1.0 && 1.0 <= r2.hi)) {
            std::fprintf(stderr, "COLLAR TM GUARD M2b FAIL (mul2 hi_ord): [%.6e, %.6e]\n", r2.lo, r2.hi);
            return false;
        }
        TM3_3D a3, b3; a3.c3[0] = 1.0; b3.c3[0] = 1.0;
        Iv r3 = mul3(a3, b3).range();
        if (!(r3.lo <= 1.0 && 1.0 <= r3.hi)) {
            std::fprintf(stderr, "COLLAR TM GUARD M2c FAIL (mul3 hi_ord): [%.6e, %.6e]\n", r3.lo, r3.hi);
            return false;
        }
    }
    // Guard M3: collar radial 4th-order remainder on wide radial box (tau in [0, 0.25] => wide dr0!)
    // Independent exact-Q(sqrt(5)) reference values at Chart_FV(0,0,0,0,0, tau=0 & tau=0.25):
    //   P(tau=0.0, r=2.0)  = -0.010629322034818412
    //   P(tau=0.25, r=2.5) = -61.21491394581307
    {
        Box6 Bw = {{0.0, 0.0, 0.0, 0.0, 0.0, 0.0}, {1e-4, 1e-4, 1e-4, 1e-4, 1e-4, 0.25}};
        TM3_6D Pw; bool pr = false;
        eval_chart_fv(Bw, Pw, pr);
        if (pr) { std::fprintf(stderr, "COLLAR TM GUARD M3 FAIL: unexpected prune on wide FV box\n"); return false; }
        double lb = Pw.lower_bound(), ub = Pw.upper_bound();
        double v_hi = -61.21491394581307;
        double v_lo = -0.010629322034818412;
        if (!(lb <= v_hi && v_hi <= ub && lb <= v_lo && v_lo <= ub)) {
            std::fprintf(stderr, "COLLAR TM GUARD M3 FAIL (radial 4th-order rem): v(2.5)=%.10e, v(2.0)=%.10e outside [%.10e, %.10e]\n",
                         v_hi, v_lo, lb, ub);
            return false;
        }
    }
    // Guard M5: TM3_6D::upper_bound and lower_bound include cubic terms
    {
        TM3_6D t;
        t.c3[0] = 1.0;
        if (!(t.upper_bound() >= 1.0 && t.lower_bound() <= -1.0)) {
            std::fprintf(stderr, "COLLAR TM GUARD M5 FAIL (TM3_6D cubic bound): [%.6e, %.6e]\n", t.lower_bound(), t.upper_bound());
            return false;
        }
    }
    // Guard REF: Independent exact-Q(sqrt(5)) reference checkpoint at Chart_FV(0,0,0,0,0, tau=0)!
    // Exact certified value from cert_102c_m12_60grp_sealed_v4.json: P = -0.010629322034818412
    {
        Box6 Bref = {{0.0, 0.0, 0.0, 0.0, 0.0, 0.0}, {1e-5, 1e-5, 1e-5, 1e-5, 1e-5, 1e-5}};
        TM3_6D Pref; bool pr = false;
        eval_chart_fv(Bref, Pref, pr);
        double ref_val = -0.010629322034818412;
        if (pr || !(Pref.lower_bound() <= ref_val && ref_val <= Pref.upper_bound())) {
            std::fprintf(stderr, "COLLAR TM GUARD REF FAIL: exact Q(sqrt(5)) checkpoint %.12f outside [%.12f, %.12f]!\n",
                         ref_val, Pref.lower_bound(), Pref.upper_bound());
            return false;
        }
    }
    finish_tm();
    return true;
}

static bool verify_collar_root_grid(const std::vector<Box6>& roots, int mode, double tau_lo, double tau_hi) {
    if ((int)roots.size() != 1152) {
        std::fprintf(stderr, "COLLAR ROOT GRID FAIL: expected 1152 roots, got %zu\n", roots.size());
        return false;
    }
    for (const Box6& b : roots) {
        for (int d = 0; d < 6; ++d) {
            if (!std::isfinite(b.lo[d]) || !std::isfinite(b.hi[d]) || b.lo[d] > b.hi[d]) return false;
        }
        if (b.lo[5] != tau_lo || b.hi[5] != tau_hi) return false;
    }
    uint64_t rng = 0x123456789abcdef0ULL;
    auto urand = [&]() { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; return (double)((rng * 2685821657736338717ULL) >> 11) * 0x1.0p-53; };
    const double s5 = std::sqrt(5.0);
    const double r2_disk = 14.0 - 6.0 * s5;
    const double r_disk = std::sqrt(r2_disk);
    const double tan_pi10 = std::tan(3.14159265358979323846 / 10.0);
    const double inv_phi = 0.5 * (s5 - 1.0);
    for (int k = 0; k < 250; ++k) {
        double pt[6];
        if (k < 4) {
            double ang = k * 1.5707963267948966;
            pt[0] = r_disk * std::cos(ang);
            pt[1] = r_disk * std::sin(ang);
        } else {
            double rad = std::sqrt(r2_disk * urand());
            double ang = 6.283185307179586 * urand();
            pt[0] = rad * std::cos(ang);
            pt[1] = rad * std::sin(ang);
        }
        if (mode == 0) {
            pt[2] = (k == 0) ? 1.0 : ((k == 1) ? 0.0 : urand());
            pt[3] = (k == 0) ? 1.0 : ((k == 1) ? 0.0 : pt[2] * urand());
            pt[4] = (k == 0) ? tan_pi10 : ((k == 1) ? (-tan_pi10) : ((-1.0 + 2.0 * urand()) * tan_pi10));
        } else {
            pt[4] = (k == 0) ? inv_phi : ((k == 1) ? 0.0 : (urand() * inv_phi));
            pt[2] = (k == 0) ? inv_phi : ((k == 1) ? 0.0 : (pt[4] * urand()));
            pt[3] = (k == 0) ? 1.0 : ((k == 1) ? 0.0 : urand());
        }
        pt[5] = (k == 0) ? tau_lo : ((k == 1) ? tau_hi : (tau_lo + (tau_hi - tau_lo) * urand()));
        bool hit = false;
        for (const Box6& b : roots) {
            if (b.lo[0] <= pt[0] && pt[0] <= b.hi[0] && b.lo[1] <= pt[1] && pt[1] <= b.hi[1] &&
                b.lo[2] <= pt[2] && pt[2] <= b.hi[2] && b.lo[3] <= pt[3] && pt[3] <= b.hi[3] &&
                b.lo[4] <= pt[4] && pt[4] <= b.hi[4] && b.lo[5] <= pt[5] && pt[5] <= b.hi[5]) {
                hit = true; break;
            }
        }
        if (!hit) {
            std::fprintf(stderr, "COLLAR ROOT GRID COVERAGE GUARD M8 FAIL (mode=%d pt #%d)!\n", mode, k);
            return false;
        }
    }
    return true;
}

static bool run_collar_soundness_audit(double audit_tau_lo, double audit_tau_hi) {
    if (!run_collar_tm_mutation_guards()) return false;
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    auto urand = [&]() { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; return (double)((rng * 2685821657736338717ULL) >> 11) * 0x1.0p-53; };
    double Q0[3][3], U0[3][3], LK[3][3];
    for (int i=0;i<3;++i) for(int j=0;j<3;++j) {
        Q0[i][j] = 0.5*(Q0_FV_IV[i][j].lo + Q0_FV_IV[i][j].hi);
        U0[i][j] = 0.5*(U0_V0_IV[i][j].lo + U0_V0_IV[i][j].hi);
        LK[i][j] = 0.5*(LK_FV_IV[i][j].lo + LK_FV_IV[i][j].hi);
    }
    const double two_s5 = 2.0 / std::sqrt(5.0);
    const double sq_1ip = std::sqrt(1.0 + 0.5*(INV_PHI_IV.lo+INV_PHI_IV.hi)*0.5*(INV_PHI_IV.lo+INV_PHI_IV.hi));
    double t_span = std::max(0.005, audit_tau_hi - audit_tau_lo);

    int tested = 0, unpruned = 0;
    for (int mode = 0; mode < 3; ++mode) {
        for (int b = 0; b < 80; ++b) {
            Box6 B;
            double w = 0.015;
            double ru = std::sqrt(urand() * 0.40), ang = urand() * 6.283185307179586;
            B.lo[0] = ru*std::cos(ang) - w; B.hi[0] = B.lo[0] + 2*w;
            B.lo[1] = ru*std::sin(ang) - w; B.hi[1] = B.lo[1] + 2*w;
            if (mode == 0) {
                double p = 0.1 + 0.8*urand(), q = urand() * p;
                double tp = (2*urand() - 1.0) * 0.30;
                B.lo[2] = std::max(0.0, p - w); B.hi[2] = std::min(1.0, p + w);
                B.lo[3] = std::max(0.0, q - w); B.hi[3] = std::min(B.hi[2], q + w);
                B.lo[4] = tp - w; B.hi[4] = tp + w;
            } else {
                double sp = 0.08 + 0.50*urand(), sa = urand() * sp, tt = 0.05 + 0.90*urand();
                B.lo[2] = std::max(0.0, sa - w); B.hi[2] = std::min(0.618, sa + w);
                B.lo[3] = std::max(0.0, tt - w); B.hi[3] = std::min(1.0, tt + w);
                B.lo[4] = std::max(B.lo[2], sp - w); B.hi[4] = std::min(0.618, sp + w);
            }
            double t0 = audit_tau_lo + urand() * t_span;
            B.lo[5] = t0; B.hi[5] = std::min(audit_tau_hi + 0.005, t0 + 0.004);

            start_tm();
            TM3_6D P; bool pr = false;
            if (mode == 0) eval_chart_fv(B, P, pr);
            else eval_chart_ee(B, mode == 1 ? 1 : -1, P, pr);
            if (pr) { finish_tm(); continue; }
            double lb = P.lower_bound(), ub = P.upper_bound();
            finish_tm();
            unpruned++;

            std::fesetround(FE_TONEAREST);
            for (int c = 0; c < 12; ++c) {
                double pt[6];
                for (int d = 0; d < 6; ++d) {
                    if (c == 0) pt[d] = 0.5*(B.lo[d] + B.hi[d]);
                    else if (c <= 8) pt[d] = ((c & (1 << (d % 3))) ? B.hi[d] : B.lo[d]);
                    else pt[d] = B.lo[d] + urand() * (B.hi[d] - B.lo[d]);
                }
                double u[3], R[3][3], rc = 0.0;
                double su = std::sqrt(1.0 + pt[0]*pt[0] + pt[1]*pt[1]);
                if (mode == 0) {
                    for (int i=0;i<3;++i) u[i] = (Q0[i][0] + pt[0]*Q0[i][1] + pt[1]*Q0[i][2]) / su;
                    double p=pt[2], q=pt[3], tp=pt[4];
                    double nrm = std::sqrt(1.0 + p*p + q*q + two_s5*(p + q + p*q));
                    double wl[3];
                    for (int k=0;k<3;++k) wl[k] = (LK[0][k] + p*LK[1][k] + q*LK[2][k]) / nrm;
                    double v1=wl[0], v2=wl[1], v3=wl[2], dd=1.0+v1;
                    double AlT[3][3] = {{v1,v2,v3},{-v2,1-v2*v2/dd,-v2*v3/dd},{-v3,-v2*v3/dd,1-v3*v3/dd}};
                    double AT[3][3];
                    for(int i=0;i<3;++i) for(int j=0;j<3;++j) AT[i][j] = AlT[i][0]*U0[j][0]+AlT[i][1]*U0[j][1]+AlT[i][2]*U0[j][2];
                    double cp=(1-tp*tp)/(1+tp*tp), sp=2*tp/(1+tp*tp);
                    double M[3][3];
                    for(int j=0;j<3;++j){ M[0][j]=AT[0][j]; M[1][j]=cp*AT[1][j]+sp*AT[2][j]; M[2][j]=-sp*AT[1][j]+cp*AT[2][j]; }
                    for(int i=0;i<3;++i) for(int j=0;j<3;++j) R[i][j]=Q0[i][0]*M[0][j]+Q0[i][1]*M[1][j]+Q0[i][2]*M[2][j];
                    rc = (1.0 + (1.0 + p + q)/nrm) * su;
                } else {
                    double sa_v=pt[2], tt=pt[3], sp_v=pt[4];
                    double ca=1.0/std::sqrt(1+sa_v*sa_v), sa=sa_v*ca;
                    double cp=1.0/std::sqrt(1+sp_v*sp_v), sp=sp_v*cp;
                    double ct=(mode==1?1.0:-1.0)*(1-tt*tt)/(1+tt*tt), st=2*tt/(1+tt*tt);
                    double ZP[3][3] = {{ct,-st*cp,st*sp},{st,ct*cp,-ct*sp},{0,sp,cp}};
                    for(int j=0;j<3;++j){ R[0][j]=ZP[0][j]; R[1][j]=ca*ZP[1][j]-sa*ZP[2][j]; R[2][j]=sa*ZP[1][j]+ca*ZP[2][j]; }
                    u[0]=pt[0]/su; u[1]=(pt[1]*ca-sa)/su; u[2]=(pt[1]*sa+ca)/su;
                    rc = sq_1ip * (ca + cp) * su;
                }
                double val = eval_P_scalar_102c(u, R, (1.0 + pt[5]) * rc);
                double tol = 1e-8 * std::max(1.0, std::fabs(val));
                if (val < lb - tol || val > ub + tol) {
                    std::fprintf(stderr, "102c COLLAR AUDIT FAIL mode=%d box=%d c=%d: val=%.12e outside [%.12e, %.12e]\n", mode, b, c, val, lb, ub);
                    return false;
                }
                tested++;
            }
        }
    }
    start_tm();
    if (unpruned < 30) { std::fprintf(stderr, "102c COLLAR AUDIT FAIL: too few unpruned boxes (%d)\n", unpruned); return false; }
    std::printf("102c COLLAR SOUNDNESS AUDIT PASS (TM guards E1/M1/M2/M3/M5/REF + %d unpruned boxes, %d exact corner+mid+rand evaluations inside [lb, ub]!)\n", unpruned, tested);
    std::fflush(stdout);
    return true;
}

// ===========================================================================
// 9. Work-Stealing Branch-and-Bound Driver (ALL 4 Astra-Xhigh Hardening Rules!)
// ===========================================================================
struct WorkItem { Box6 B; int depth; };
static std::mutex g_mtx;
static std::condition_variable g_cv;
static std::vector<WorkItem> g_stack;
static std::atomic<int> g_idle{0};
static int g_active = 0;
static bool g_done = false;
static std::atomic<long long> g_nodes{0}, g_neg{0}, g_pruned{0}, g_uncert{0};
static std::atomic<int> g_reached_depth{0};
static int g_mode = 0, g_max_depth = 52, g_num_threads = 8;
static long long g_max_nodes = 0, g_uncert_cap = 8;

static void certify_box(const Box6& root_B, int root_d) {
    struct Frame { Box6 b; int d; };
    std::vector<Frame> stk;
    stk.reserve(128);
    stk.push_back({root_B, root_d});
    while (!stk.empty()) {
        if (g_uncert.load(std::memory_order_relaxed) >= g_uncert_cap) return;
        if (g_max_nodes > 0 && g_nodes.load(std::memory_order_relaxed) >= g_max_nodes) return;
        Frame cur = stk.back(); stk.pop_back();
        g_nodes.fetch_add(1, std::memory_order_relaxed);
        int prev_d = g_reached_depth.load(std::memory_order_relaxed);
        while (cur.d > prev_d && !g_reached_depth.compare_exchange_weak(prev_d, cur.d, std::memory_order_relaxed)) {}

        TM3_6D P; bool pr = false;
        if (g_mode == 0) eval_chart_fv(cur.b, P, pr);
        else eval_chart_ee(cur.b, g_mode == 1 ? 1 : -1, P, pr);
        if (pr) { g_pruned.fetch_add(1, std::memory_order_relaxed); continue; }

        double ub = P.upper_bound();
        if (!std::isfinite(ub)) fail_tm("non-finite collar ub");
        if (ub < 0.0) { g_neg.fetch_add(1, std::memory_order_relaxed); continue; }

        if (cur.d >= g_max_depth) {
            long long uc = g_uncert.fetch_add(1, std::memory_order_relaxed) + 1;
            if (uc <= g_uncert_cap) {
                std::printf("  COLLAR_UNCERT mode=%d depth=%d ub=%+.6e c0=%+.6e x=[%.6f,%.6f,%.6f,%.6f,%.6f,%.6f]\n",
                            g_mode, cur.d, ub, P.c0,
                            0.5*(cur.b.lo[0]+cur.b.hi[0]), 0.5*(cur.b.lo[1]+cur.b.hi[1]),
                            0.5*(cur.b.lo[2]+cur.b.hi[2]), 0.5*(cur.b.lo[3]+cur.b.hi[3]),
                            0.5*(cur.b.lo[4]+cur.b.hi[4]), 0.5*(cur.b.lo[5]+cur.b.hi[5]));
                std::fflush(stdout);
            }
            continue;
        }
        int best_dim = 0;
        if (cur.d % 4 == 3) {
            double best_w = -1.0;
            for (int k = 0; k < 5; ++k) {
                double w = cur.b.hi[k] - cur.b.lo[k];
                if (w > best_w) { best_w = w; best_dim = k; }
            }
        } else {
            double sc[6]; P.dim_scores(sc);
            double best_s = -1.0;
            for (int k = 0; k < 6; ++k) {
                if (cur.b.hi[k] <= cur.b.lo[k]) continue;
                if (sc[k] > best_s) { best_s = sc[k]; best_dim = k; }
            }
        }
        double m = 0.5 * (cur.b.lo[best_dim] + cur.b.hi[best_dim]);
        Box6 L = cur.b, R = cur.b; L.hi[best_dim] = m; R.lo[best_dim] = m;
        if (g_idle.load(std::memory_order_relaxed) > 0 && cur.d <= 28) {
            std::lock_guard<std::mutex> lk(g_mtx);
            g_stack.push_back({R, cur.d + 1});
            g_cv.notify_one();
            stk.push_back({L, cur.d + 1});
        } else {
            stk.push_back({R, cur.d + 1});
            stk.push_back({L, cur.d + 1});
        }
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

    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <FV|EE_pos|EE_neg> [--tau-lo 0] [--tau-hi 0.02001] [--threads 8] [--depth 52] [--bench N] [--max-nodes M]\n", argv[0]);
        return 2;
    }
    const char* mode_s = argv[1];
    if (std::strcmp(mode_s, "FV") == 0) g_mode = 0;
    else if (std::strcmp(mode_s, "EE_pos") == 0) g_mode = 1;
    else if (std::strcmp(mode_s, "EE_neg") == 0) g_mode = 2;
    else { std::fprintf(stderr, "Unknown mode: %s\n", mode_s); return 2; }

    double tau_lo = 0.0;
    double tau_hi = div_up(2001.0, 100000.0); // 0.02001 strictly overlaps eps_bulk = 1/50 = 0.02!
    int bench_n = 0, shard_k = 0, shard_m = 1;
    for (int i = 2; i < argc; ++i) {
        long long iv1 = 0, iv2 = 0;
        if (std::strcmp(argv[i], "--tau-lo") == 0 && i+1 < argc) {
            if (!parse_double_rnd(argv[++i], FE_DOWNWARD, tau_lo)) { std::fprintf(stderr, "Invalid --tau-lo\n"); return 2; }
        } else if (std::strcmp(argv[i], "--tau-hi") == 0 && i+1 < argc) {
            if (!parse_double_rnd(argv[++i], FE_UPWARD, tau_hi)) { std::fprintf(stderr, "Invalid --tau-hi\n"); return 2; }
        } else if (std::strcmp(argv[i], "--threads") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv1) || iv1 < 1 || iv1 > 256) { std::fprintf(stderr, "Invalid --threads (must be 1..256)\n"); return 2; }
            g_num_threads = (int)iv1;
        } else if (std::strcmp(argv[i], "--depth") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv1) || iv1 < 0 || iv1 > 200) { std::fprintf(stderr, "Invalid --depth\n"); return 2; }
            g_max_depth = (int)iv1;
        } else if (std::strcmp(argv[i], "--bench") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv1) || iv1 < 0 || iv1 > 1000000) { std::fprintf(stderr, "Invalid --bench\n"); return 2; }
            bench_n = (int)iv1;
        } else if (std::strcmp(argv[i], "--shard") == 0 && i+2 < argc) {
            if (!parse_ll(argv[i+1], iv1) || !parse_ll(argv[i+2], iv2)) { std::fprintf(stderr, "Invalid --shard\n"); return 2; }
            shard_k = (int)iv1; shard_m = (int)iv2; i += 2;
        } else if (std::strcmp(argv[i], "--max-nodes") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv1) || iv1 < 0) { std::fprintf(stderr, "Invalid --max-nodes\n"); return 2; }
            g_max_nodes = iv1;
        } else if (std::strcmp(argv[i], "--cegar-cap") == 0 && i+1 < argc) {
            if (!parse_ll(argv[++i], iv1) || iv1 < 1) { std::fprintf(stderr, "Invalid --cegar-cap\n"); return 2; }
            g_uncert_cap = iv1;
        } else {
            std::fprintf(stderr, "Unknown or incomplete CLI option: %s\n", argv[i]);
            return 2;
        }
    }
    if (g_num_threads < 1 || !std::isfinite(tau_lo) || !std::isfinite(tau_hi) ||
        tau_lo < 0.0 || tau_hi < tau_lo || g_max_depth < 0 || shard_m < 1 || shard_k < 0 || shard_k >= shard_m) {
        std::fprintf(stderr, "Invalid certification parameters\n");
        return 2;
    }
    finish_tm();
    if (!run_collar_soundness_audit(tau_lo, tau_hi)) return 2;

    double r_u_hi = sqrt_up(R2_DISK_HI);
    std::vector<Box6> roots;
    if (g_mode == 0) {
        // Chart_FV: ua, ub in [-r_u_hi, r_u_hi] (6x6), p, q in [0, 1] (3x3, q<=p), tp in [-TAN_PI10_HI_C, TAN_PI10_HI_C] (4)
        const int NU = 6, NP = 3, NT = 4;
        double ug[NU+1], pg[NP+1], tg[NT+1];
        for (int i=0;i<=NU;++i) ug[i] = (i==0)?(-r_u_hi):((i==NU)?r_u_hi:(-r_u_hi + (2.0*r_u_hi)*i/NU));
        for (int i=0;i<=NP;++i) pg[i] = (i==0)?0.0:((i==NP)?1.0:(1.0*i/NP));
        for (int i=0;i<=NT;++i) tg[i] = (i==0)?(-TAN_PI10_HI_C):((i==NT)?TAN_PI10_HI_C:(-TAN_PI10_HI_C + (2.0*TAN_PI10_HI_C)*i/NT));
        for(int ia=0;ia<NU;++ia) for(int ib=0;ib<NU;++ib) {
            double uam = (ug[ia]>0)?ug[ia]:((ug[ia+1]<0)?-ug[ia+1]:0.0);
            double ubm = (ug[ib]>0)?ug[ib]:((ug[ib+1]<0)?-ug[ib+1]:0.0);
            if (add_dn(mul_dn(uam,uam), mul_dn(ubm,ubm)) > R2_DISK_HI) continue;
            for(int ip=0;ip<NP;++ip) for(int iq=0;iq<NP;++iq) {
                if (pg[iq] > pg[ip+1]) continue;
                for(int it=0;it<NT;++it)
                    roots.push_back({{ug[ia],ug[ib],pg[ip],pg[iq],tg[it],tau_lo},{ug[ia+1],ug[ib+1],pg[ip+1],pg[iq+1],tg[it+1],tau_hi}});
            }
        }
    } else {
        // Chart_EE: ua, ub in [-r_u_hi, r_u_hi] (6x6), s_a, s_p in [0, INV_PHI_HI_C] (3x3, s_a<=s_p), t_th in [0, 1] (4)
        const int NU = 6, NS = 3, NT = 4;
        double ug[NU+1], sg[NS+1], tg[NT+1];
        for (int i=0;i<=NU;++i) ug[i] = (i==0)?(-r_u_hi):((i==NU)?r_u_hi:(-r_u_hi + (2.0*r_u_hi)*i/NU));
        for (int i=0;i<=NS;++i) sg[i] = (i==0)?0.0:((i==NS)?INV_PHI_HI_C:(INV_PHI_HI_C*i/NS));
        for (int i=0;i<=NT;++i) tg[i] = (i==0)?0.0:((i==NT)?1.0:(1.0*i/NT));
        for(int ia=0;ia<NU;++ia) for(int ib=0;ib<NU;++ib) {
            double uam = (ug[ia]>0)?ug[ia]:((ug[ia+1]<0)?-ug[ia+1]:0.0);
            double ubm = (ug[ib]>0)?ug[ib]:((ug[ib+1]<0)?-ug[ib+1]:0.0);
            if (add_dn(mul_dn(uam,uam), mul_dn(ubm,ubm)) > R2_DISK_HI) continue;
            for(int isa=0;isa<NS;++isa) for(int isp=0;isp<NS;++isp) {
                if (sg[isa] > sg[isp+1]) continue;
                for(int it=0;it<NT;++it)
                    roots.push_back({{ug[ia],ug[ib],sg[isa],tg[it],sg[isp],tau_lo},{ug[ia+1],ug[ib+1],sg[isa+1],tg[it+1],sg[isp+1],tau_hi}});
            }
        }
    }

    if (!verify_collar_root_grid(roots, g_mode, tau_lo, tau_hi)) return 2;

    int total_roots = (int)roots.size();
    std::vector<Box6> run_roots;
    if (bench_n > 0 && bench_n < total_roots) {
        for (int i = 0; i < bench_n; ++i) run_roots.push_back(roots[(int)((long long)i * total_roots / bench_n)]);
    } else {
        for (int i = 0; i < total_roots; ++i) if (i % shard_m == shard_k) run_roots.push_back(roots[i]);
    }

    auto t0 = std::chrono::steady_clock::now();
    g_stack.clear();
    for (int k = (int)run_roots.size() - 1; k >= 0; --k) g_stack.push_back({run_roots[k], 0});
    g_active = 0; g_done = false; g_idle.store(0);
    std::vector<std::thread> pool;
    for (int t = 0; t < g_num_threads; ++t) {
        pool.emplace_back([&]() {
            start_tm();
            while (true) {
                WorkItem it;
                {
                    std::unique_lock<std::mutex> lk(g_mtx);
                    while (g_stack.empty() && !g_done) {
                        if (g_active == 0) { g_done = true; g_cv.notify_all(); break; }
                        g_idle.fetch_add(1); g_cv.wait(lk); g_idle.fetch_sub(1);
                    }
                    if (g_done && g_stack.empty()) break;
                    it = g_stack.back(); g_stack.pop_back(); g_active++;
                }
                certify_box(it.B, it.depth);
                {
                    std::lock_guard<std::mutex> lk(g_mtx);
                    g_active--;
                    if (g_active == 0 && g_stack.empty()) { g_done = true; g_cv.notify_all(); }
                }
            }
            finish_tm();
        });
    }
    for (auto& th : pool) th.join();
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    long long sel = (long long)run_roots.size();
    long long n_tot = g_nodes.load(), n_neg = g_neg.load(), n_pr = g_pruned.load(), n_unc = g_uncert.load();
    double est = dt * ((double)total_roots / std::max(1LL, sel));
    finish_tm();
    bool capped = (g_max_nodes > 0 && n_tot >= g_max_nodes);
    bool partial = (sel != 1152 || total_roots != 1152 || shard_m != 1 || shard_k != 0 || bench_n > 0);
    bool queue_clean = (g_num_threads >= 1 && total_roots == 1152 && sel > 0 && g_done && g_active == 0 && g_stack.empty());
    __int128 lhs_tree = (__int128)n_tot;
    __int128 rhs_tree = (__int128)2 * ((__int128)n_neg + (__int128)n_pr) - (__int128)sel;
    bool tree_ok = (n_tot >= sel && lhs_tree == rhs_tree);
    bool strict_pass = (!capped && !partial && g_max_nodes == 0 && queue_clean && n_unc == 0 && tree_ok);
    const char* st = capped ? "CAPPED" : ((n_unc == 0 && queue_clean && tree_ok) ? (partial ? "PARTIAL" : "PASS") : "FAIL");
    // Switch to FE_TONEAREST purely for human-readable decimal formatting (exact hex unaffected!)
    std::fesetround(FE_TONEAREST);
    std::printf("COLLAR_102C_%s tau=[%.6f, %.6f] hex=[%a, %a] (%lld/%d roots, shard %d/%d, %d threads): wall=%.3fs (est_full=%.2fs) | nodes=%lld (%.0f/s) maxD=%d | neg=%lld pruned=%lld uncert=%lld tree_ok=%d | hdr=%s src=%s -> %s\n",
                mode_s, tau_lo, tau_hi, tau_lo, tau_hi, sel, total_roots, shard_k, shard_m, g_num_threads, dt, est,
                n_tot, n_tot/std::max(1e-6, dt), g_reached_depth.load(),
                n_neg, n_pr, n_unc, (int)tree_ok, CERT_HDR_SHA256, CERT_SRC_SHA256, st);
    std::printf("PROVENANCE: header=%s hdr_sha256=%s src_sha256=%s bin_sha256=%s flags=max_depth:%d,cegar_cap:%lld,max_nodes:%lld\n",
                CERT_HEADER, CERT_HDR_SHA256, CERT_SRC_SHA256, bin_sha.c_str(),
                g_max_depth, g_uncert_cap, g_max_nodes);
    if (strict_pass) return 0;
    return (capped || partial) ? 3 : 1;
}

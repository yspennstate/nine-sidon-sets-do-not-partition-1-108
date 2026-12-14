// Independent verification of the main theorem:
// 1. Proves optimal Golomb ruler lengths G(k) for k = 1..11 from scratch (pure backtracking, no heuristics).
// 2. Enumerates ALL normalized 12-mark and 13-mark Golomb rulers of length <= 107 (and <= 108 to cross-check RRG Table 5).
// 3. Computes SHA-256 of lexicographically sorted normalized 12-mark tuples (12 bytes each).
// 4. Directly verifies Sidon property (all pair sums a+b, a<=b distinct) for every emitted ruler.
// 5. Enumerates ALL cliques (unpruned) in L(U, T) for R in {empty, A, B, A+1, B+1, A u (B+1)},
//    recording exact clique counts and exact maximum savings at every size d, plus explicit attaining witnesses.
// 6. Cross-checks maximum clique savings using an independent vertex ordering & direct 128-bit point-mask compatibility.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using u128 = unsigned __int128;
using u64 = uint64_t;
using u32 = uint32_t;
using u8 = uint8_t;

// -------------------- Minimal self-contained SHA-256 --------------------
struct SHA256 {
    u32 state[8];
    u64 bitlen;
    u8 data[64];
    size_t datalen;

    static inline u32 rotr(u32 x, u32 n) { return (x >> n) | (x << (32 - n)); }

    void init() {
        state[0] = 0x6a09e667; state[1] = 0xbb67ae85;
        state[2] = 0x3c6ef372; state[3] = 0xa54ff53a;
        state[4] = 0x510e527f; state[5] = 0x9b05688c;
        state[6] = 0x1f83d9ab; state[7] = 0x5be0cd19;
        bitlen = 0;
        datalen = 0;
    }

    void transform() {
        static const u32 k[64] = {
            0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
            0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
            0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
            0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
            0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
            0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
            0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
            0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
        };
        u32 m[64];
        for (int i = 0; i < 16; ++i)
            m[i] = (u32(data[4*i]) << 24) | (u32(data[4*i+1]) << 16) | (u32(data[4*i+2]) << 8) | u32(data[4*i+3]);
        for (int i = 16; i < 64; ++i) {
            u32 s0 = rotr(m[i-15], 7) ^ rotr(m[i-15], 18) ^ (m[i-15] >> 3);
            u32 s1 = rotr(m[i-2], 17) ^ rotr(m[i-2], 19) ^ (m[i-2] >> 10);
            m[i] = m[i-16] + s0 + m[i-7] + s1;
        }
        u32 a=state[0], b=state[1], c=state[2], d=state[3], e=state[4], f=state[5], g=state[6], h=state[7];
        for (int i = 0; i < 64; ++i) {
            u32 S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            u32 ch = (e & f) ^ ((~e) & g);
            u32 t1 = h + S1 + ch + k[i] + m[i];
            u32 S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            u32 maj = (a & b) ^ (a & c) ^ (b & c);
            u32 t2 = S0 + maj;
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        state[0]+=a; state[1]+=b; state[2]+=c; state[3]+=d;
        state[4]+=e; state[5]+=f; state[6]+=g; state[7]+=h;
    }

    void update(const u8* buf, size_t len) {
        for (size_t i = 0; i < len; ++i) {
            data[datalen++] = buf[i];
            if (datalen == 64) { transform(); bitlen += 512; datalen = 0; }
        }
    }

    std::string final_hex() {
        size_t i = datalen;
        data[i++] = 0x80;
        if (datalen < 56) {
            while (i < 56) data[i++] = 0;
        } else {
            while (i < 64) data[i++] = 0;
            transform();
            std::memset(data, 0, 56);
        }
        bitlen += u64(datalen) * 8;
        for (int j = 0; j < 8; ++j) data[63 - j] = u8(bitlen >> (8 * j));
        transform();
        std::ostringstream oss;
        oss << std::hex << std::setfill('0');
        for (int j = 0; j < 8; ++j) oss << std::setw(8) << state[j];
        return oss.str();
    }
};

// -------------------- Step 1: Compute and prove optimal Golomb ruler lengths G(k) --------------------
int G_len[14];

bool exists_ruler_dfs(int target_k, int max_span, int depth, int last, u128 rev_mask, u128 diff_mask) {
    if (depth == target_k) return true;
    int rem_gaps = target_k - depth; // remaining marks = rem_gaps, suffix has rem_gaps + 1 marks
    int max_next = max_span - G_len[rem_gaps]; // Wait: suffix from next mark has rem_gaps marks -> span >= G_len[rem_gaps]
    for (int y = last + 1; y <= max_next; ++y) {
        int g = y - last;
        u128 new_diffs = rev_mask << g;
        if ((new_diffs & diff_mask) == 0) {
            if (exists_ruler_dfs(target_k, max_span, depth + 1, y, new_diffs | u128(1), diff_mask | new_diffs))
                return true;
        }
    }
    return false;
}

void compute_G_lengths() {
    G_len[0] = 0;
    G_len[1] = 0;
    G_len[2] = 1;
    for (int k = 3; k <= 11; ++k) {
        // Minimum possible span is at least k*(k-1)/2
        int span = k * (k - 1) / 2;
        while (!exists_ruler_dfs(k, span, 1, 0, u128(1), u128(0))) {
            ++span;
        }
        G_len[k] = span;
    }
    std::cout << "Proved optimal Golomb ruler spans G(k) for k=1..11:\n";
    for (int k = 1; k <= 11; ++k) {
        std::cout << "  G(" << k << ") = " << G_len[k] << "\n";
    }
}

// -------------------- Step 2: Exhaustive enumeration using ONLY proved G(k) bounds --------------------
struct Ruler12 {
    std::array<u8, 12> m;
};
struct Ruler13 {
    std::array<u8, 13> m;
};

static bool check_sidon_by_sums(const u8* m, int len) {
    bool seen[256] = {false};
    for (int i = 0; i < len; ++i) {
        if (i > 0 && m[i] <= m[i - 1]) return false;
        for (int j = i; j < len; ++j) {
            int s = int(m[i]) + int(m[j]);
            if (seen[s]) return false;
            seen[s] = true;
        }
    }
    return true;
}

void enumerate_rulers(int max_span, std::vector<Ruler12>& out12, std::vector<Ruler13>& out13) {
    u8 cur[13];
    cur[0] = 0;
    auto dfs = [&](auto& self, int depth, int last, u128 rev_mask, u128 diff_mask) -> void {
        if (depth == 12) {
            Ruler12 r;
            for (int i = 0; i < 12; ++i) r.m[i] = cur[i];
            out12.push_back(r);
            // Try extending to 13 marks with NO pruning at all
            for (int y = last + 1; y <= max_span; ++y) {
                int g = y - last;
                u128 nd = rev_mask << g;
                if ((nd & diff_mask) == 0) {
                    Ruler13 r13;
                    for (int i = 0; i < 12; ++i) r13.m[i] = cur[i];
                    r13.m[12] = u8(y);
                    out13.push_back(r13);
                }
            }
            return;
        }
        // Remaining marks after placing next mark at y: (12 - depth - 1) additional marks,
        // so the suffix starting at y has (12 - depth) marks and span >= G_len[12 - depth].
        int rem_marks = 12 - depth;
        int max_y = max_span - G_len[rem_marks];
        for (int y = last + 1; y <= max_y; ++y) {
            int g = y - last;
            u128 nd = rev_mask << g;
            if ((nd & diff_mask) == 0) {
                cur[depth] = u8(y);
                self(self, depth + 1, y, nd | u128(1), diff_mask | nd);
            }
        }
    };
    dfs(dfs, 1, 0, u128(1), u128(0));
}

// -------------------- Weight function --------------------
static inline int weight_point(int x) {
    int a = 45 - x;
    int b = x - 64;
    return std::max({a, 0, b});
}

// -------------------- Step 3: Exact unpruned clique enumeration & independent cross-check --------------------
struct Vertex {
    u128 mask; // bit x set iff x in S (1 <= x <= 108)
    int w;
    int saving;
    std::array<u8, 12> pts;
};

struct CliqueResult {
    int num_vertices;
    std::array<u64, 10> count_by_size{};
    std::array<int, 10> max_saving_by_size{};
    std::array<std::vector<int>, 10> best_clique_by_size{};
    int overall_max_saving = 0;
    int overall_best_d = 0;
};

// Exact unpruned enumeration of ALL cliques in L(U, T) using bitsets (64-bit words)
CliqueResult run_exact_unpruned_cliques(const std::vector<Vertex>& verts) {
    CliqueResult res;
    int n = (int)verts.size();
    res.num_vertices = n;
    res.max_saving_by_size.fill(-1);

    int words = (n + 63) / 64;
    // N_minus[v] = bitset of vertices u < v disjoint from v
    std::vector<std::vector<u64>> N_minus(n, std::vector<u64>(words, 0));
    for (int v = 0; v < n; ++v) {
        u128 mv = verts[v].mask;
        for (int u = 0; u < v; ++u) {
            if ((mv & verts[u].mask) == 0) {
                N_minus[v][u >> 6] |= (u64(1) << (u & 63));
            }
        }
    }

    std::vector<int> cur_clique;
    // Maintain candidate list as compact array of ints for fast iteration at depth >= 1
    // At depth 0, iterate v = 0..n-1; at depth >= 1, intersect bitset with N_minus[v]
    std::vector<std::vector<u64>> cand_stack(12, std::vector<u64>(words, 0));

    // Empty clique (d = 0)
    res.count_by_size[0] = 1;
    res.max_saving_by_size[0] = 0;

    auto visit = [&](auto& self, int d, int z, int active_words) -> void {
        res.count_by_size[d]++;
        if (z > res.max_saving_by_size[d]) {
            res.max_saving_by_size[d] = z;
            res.best_clique_by_size[d] = cur_clique;
        }
        if (z > res.overall_max_saving) {
            res.overall_max_saving = z;
            res.overall_best_d = d;
        }
        const auto& cur_bs = cand_stack[d];
        auto& next_bs = cand_stack[d + 1];
        for (int wi = 0; wi < active_words; ++wi) {
            u64 wbits = cur_bs[wi];
            while (wbits) {
                int bit = __builtin_ctzll(wbits);
                wbits &= wbits - 1;
                int v = (wi << 6) + bit;
                int next_aw = (v + 63) >> 6; // only bits < v can be set in N_minus[v]
                if (next_aw > active_words) next_aw = active_words;
                const auto& nv = N_minus[v];
                int last_nonzero = 0;
                for (int k = 0; k < next_aw; ++k) {
                    u64 val = cur_bs[k] & nv[k];
                    next_bs[k] = val;
                    if (val) last_nonzero = k + 1;
                }
                cur_clique.push_back(v);
                self(self, d + 1, z + verts[v].saving, last_nonzero);
                cur_clique.pop_back();
            }
        }
    };

    for (int v = 0; v < n; ++v) {
        int aw = (v + 63) >> 6;
        int last_nz = 0;
        for (int k = 0; k < aw; ++k) {
            cand_stack[1][k] = N_minus[v][k];
            if (N_minus[v][k]) last_nz = k + 1;
        }
        cur_clique.push_back(v);
        visit(visit, 1, verts[v].saving, last_nz);
        cur_clique.pop_back();
    }
    return res;
}

// Completely independent cross-check of maximum clique saving:
// Sort vertices by saving DESCENDING, check disjointness directly on u128 point masks (no adjacency bitsets!),
// use exact branch-and-bound upper bound = current z + sum of remaining candidates' savings (valid upper bound).
int run_independent_bnb_max_clique(std::vector<Vertex> verts) {
    std::sort(verts.begin(), verts.end(), [](const Vertex& a, const Vertex& b) {
        if (a.saving != b.saving) return a.saving > b.saving;
        return a.mask < b.mask;
    });
    int best = 0;
    std::vector<int> init_cands(verts.size());
    for (size_t i = 0; i < verts.size(); ++i) init_cands[i] = (int)i;

    auto dfs = [&](auto& self, const std::vector<int>& cands, int z, u128 used_pts) -> void {
        if (z > best) best = z;
        if (cands.empty()) return;
        // Upper bound: sum of all candidate savings (actually we can tighten with suffix sums)
        int rem_sum = 0;
        for (int idx : cands) rem_sum += verts[idx].saving;
        if (z + rem_sum <= best) return;

        for (size_t i = 0; i < cands.size(); ++i) {
            if (z + rem_sum <= best) return;
            int v = cands[i];
            rem_sum -= verts[v].saving;
            u128 next_used = used_pts | verts[v].mask;
            std::vector<int> next_cands;
            next_cands.reserve(cands.size() - i);
            int next_rem = 0;
            for (size_t j = i + 1; j < cands.size(); ++j) {
                int u = cands[j];
                if ((verts[u].mask & next_used) == 0) {
                    next_cands.push_back(u);
                    next_rem += verts[u].saving;
                }
            }
            if (z + verts[v].saving + next_rem > best) {
                self(self, next_cands, z + verts[v].saving, next_used);
            }
        }
    };
    dfs(dfs, init_cands, 0, u128(0));
    return best;
}

static u128 make_mask(const std::vector<int>& pts) {
    u128 m = 0;
    for (int x : pts) m |= (u128(1) << x);
    return m;
}

int main() {
    // Verify w([108])
    int w_total = 0;
    for (int x = 1; x <= 108; ++x) w_total += weight_point(x);
    std::cout << "w([108]) = " << w_total << " (expected 1980)\n";
    if (w_total != 1980) return 1;

    // 1. Prove G(1..11) from scratch
    compute_G_lengths();

    // 2. Enumerate all 12-mark and 13-mark rulers of span <= 107 (for [108])
    std::vector<Ruler12> r12_108;
    std::vector<Ruler13> r13_108;
    enumerate_rulers(107, r12_108, r13_108);

    std::cout << "\n--- [108] Enumeration Results ---\n";
    std::cout << "Normalized 12-mark tuples (span <= 107): " << r12_108.size() << "\n";
    std::cout << "Normalized 13-mark tuples (span <= 107): " << r13_108.size() << "\n";

    // Direct pair-sum Sidon check on EVERY emitted tuple + lexicographic ordering check + SHA-256
    SHA256 sha;
    sha.init();
    u64 translated_12_count = 0;
    for (size_t i = 0; i < r12_108.size(); ++i) {
        if (!check_sidon_by_sums(r12_108[i].m.data(), 12)) {
            std::cerr << "ERROR: non-Sidon 12-tuple at " << i << "\n";
            return 1;
        }
        if (i > 0 && !(r12_108[i - 1].m < r12_108[i].m)) {
            std::cerr << "ERROR: not strictly lexicographically increasing at " << i << "\n";
            return 1;
        }
        sha.update(r12_108[i].m.data(), 12);
        translated_12_count += (108 - int(r12_108[i].m[11]));
    }
    std::string digest = sha.final_hex();
    std::cout << "Translated 12-element Sidon subsets of [108]: " << translated_12_count << "\n";
    std::cout << "SHA-256 of sorted 12-mark tuples: " << digest << "\n";
    std::cout << "CHECK.md SHA-256 reference:       1e12082b195afa23f728580ed51656cc1ece304333495fb47d8ad6ba3da2647e\n";

    // Print all translated 13-element Sidon subsets of [108]
    std::vector<std::vector<int>> sets13_108;
    for (const auto& r : r13_108) {
        if (!check_sidon_by_sums(r.m.data(), 13)) {
            std::cerr << "ERROR: non-Sidon 13-tuple!\n";
            return 1;
        }
        int span = r.m[12];
        for (int h = 1; h <= 108 - span; ++h) {
            std::vector<int> s(13);
            int ws = 0;
            for (int i = 0; i < 13; ++i) { s[i] = int(r.m[i]) + h; ws += weight_point(s[i]); }
            sets13_108.push_back(s);
            std::cout << "  13-set (w=" << ws << "): {";
            for (int i = 0; i < 13; ++i) std::cout << (i ? "," : "") << s[i];
            std::cout << "}\n";
        }
    }
    std::cout << "Total translated 13-element Sidon subsets of [108]: " << sets13_108.size() << "\n";

    // Check pairwise intersections of the 13-sets
    std::cout << "Pairwise intersections among 13-sets in [108]:\n";
    for (size_t i = 0; i < sets13_108.size(); ++i) {
        for (size_t j = i + 1; j < sets13_108.size(); ++j) {
            std::vector<int> inter;
            for (int x : sets13_108[i])
                if (std::binary_search(sets13_108[j].begin(), sets13_108[j].end(), x))
                    inter.push_back(x);
            std::cout << "  (" << i << "," << j << "): size=" << inter.size() << " {";
            for (size_t k = 0; k < inter.size(); ++k) std::cout << (k ? "," : "") << inter[k];
            std::cout << "}\n";
        }
    }

    // 3. Cross-check [109] against Table 5 of Roldan-Pensado, Raggi, Garibay (arXiv:2611.41715v2)
    std::vector<Ruler12> r12_109;
    std::vector<Ruler13> r13_109;
    enumerate_rulers(108, r12_109, r13_109);
    std::vector<int> A_pts = {1,8,9,18,22,37,48,64,70,82,102,105,107};
    std::vector<int> B_pts = {1,3,6,26,38,44,60,71,86,90,99,100,107};
    auto shift_vec = [](const std::vector<int>& v, int d) {
        std::vector<int> out = v;
        for (int& x : out) x += d;
        return out;
    };
    u128 mA0 = make_mask(A_pts), mA1 = make_mask(shift_vec(A_pts, 1)), mA2 = make_mask(shift_vec(A_pts, 2));
    u128 mB0 = make_mask(B_pts), mB1 = make_mask(shift_vec(B_pts, 1));
    u64 cntA0 = 0, cntA1 = 0, cntA2 = 0, cntA0B1 = 0;
    for (const auto& r : r12_109) {
        int span = r.m[11];
        for (int h = 1; h <= 109 - span; ++h) {
            u128 sm = 0;
            for (int i = 0; i < 12; ++i) sm |= (u128(1) << (int(r.m[i]) + h));
            if ((sm & mA0) == 0) ++cntA0;
            if ((sm & mA1) == 0) ++cntA1;
            if ((sm & mA2) == 0) ++cntA2;
            if ((sm & (mA0 | mB1)) == 0) ++cntA0B1;
        }
    }
    std::cout << "\n--- Cross-check with arXiv:2611.41715v2 Table 5 on [109] ---\n";
    std::cout << "Normalized 13-mark tuples (span <= 108): " << r13_109.size() << " (expected 2)\n";
    std::cout << "|S(A0)|     = " << cntA0   << " (RRG Table 5: 191515)\n";
    std::cout << "|S(A1)|     = " << cntA1   << " (RRG Table 5: 185834)\n";
    std::cout << "|S(A2)|     = " << cntA2   << " (RRG Table 5: 174522)\n";
    std::cout << "|S(A0uB1)|  = " << cntA0B1 << " (RRG Table 5: 7285)\n";

    // 4. Build L(U, T) and compute exact unpruned cliques + independent BnB cross-check
    // Include ALL six cases (empty, A, B, A+1, B+1, A u (B+1))
    struct CaseSpec {
        std::string name;
        u128 R_mask;
        int k;
        int T;
        int t;
    };
    std::vector<CaseSpec> cases = {
        {"empty",     u128(0),     9, 241, 0},
        {"A",         mA0,         7, 260, 1},
        {"B",         mB0,         7, 260, 1},
        {"A+1",       mA1,         7, 260, 1},
        {"B+1",       mB1,         7, 260, 1},
        {"A u (B+1)", mA0 | mB1,   5, 270, 2},
    };

    std::cout << "\n--- Exact Clique Verification for [108] ---\n";
    for (const auto& cs : cases) {
        std::vector<Vertex> verts;
        int min_w_all = 1e9;
        u64 total_F_U = 0;
        for (const auto& r : r12_108) {
            int span = r.m[11];
            for (int h = 1; h <= 108 - span; ++h) {
                u128 sm = 0;
                int ws = 0;
                std::array<u8, 12> pts;
                for (int i = 0; i < 12; ++i) {
                    int p = int(r.m[i]) + h;
                    pts[i] = u8(p);
                    sm |= (u128(1) << p);
                    ws += weight_point(p);
                }
                if ((sm & cs.R_mask) != 0) continue;
                ++total_F_U;
                if (ws < min_w_all) min_w_all = ws;
                if (ws < cs.T) {
                    verts.push_back(Vertex{sm, ws, cs.T - ws, pts});
                }
            }
        }
        auto res = run_exact_unpruned_cliques(verts);
        int bnb_max = run_independent_bnb_max_clique(verts);
        int lb = cs.k * cs.T - res.overall_max_saving;
        int budget = 1980 - 393 * cs.t;

        std::cout << "\nCase R = " << cs.name << " (k=" << cs.k << ", T=" << cs.T << ", t=" << cs.t << "):\n";
        std::cout << "  |F(U)| = " << total_F_U << ", min w(S) in F(U) = " << min_w_all << "\n";
        std::cout << "  |L(U, T)| = " << res.num_vertices << "\n";
        std::cout << "  M(U, T) [unpruned] = " << res.overall_max_saving
                  << " | [independent BnB] = " << bnb_max << "\n";
        if (res.overall_max_saving != bnb_max) {
            std::cerr << "MISMATCH between unpruned clique enum and independent BnB!\n";
            return 1;
        }
        std::cout << "  kT - M = " << lb << " vs budget = " << budget
                  << " (gap = " << (lb - budget) << ")\n";
        std::cout << "  By size d:\n";
        for (int d = 0; d < 10; ++d) {
            if (res.count_by_size[d] > 0) {
                std::cout << "    d=" << d << ": count=" << res.count_by_size[d]
                          << ", max_saving=" << res.max_saving_by_size[d] << "\n";
            }
        }
        // Print and verify attaining witness clique
        const auto& wit = res.best_clique_by_size[res.overall_best_d];
        u128 union_pts = cs.R_mask;
        int sum_sav = 0;
        std::cout << "  Witness clique achieving M=" << res.overall_max_saving
                  << " (d=" << wit.size() << "):\n";
        for (int idx : wit) {
            const auto& v = verts[idx];
            if ((union_pts & v.mask) != 0) {
                std::cerr << "ERROR: witness clique not pairwise disjoint or intersects R!\n";
                return 1;
            }
            if (!check_sidon_by_sums(v.pts.data(), 12)) {
                std::cerr << "ERROR: witness member not Sidon!\n";
                return 1;
            }
            union_pts |= v.mask;
            sum_sav += v.saving;
            std::cout << "    w=" << v.w << " (sav=" << v.saving << "): {";
            for (int i = 0; i < 12; ++i) std::cout << (i ? "," : "") << int(v.pts[i]);
            std::cout << "}\n";
        }
        if (sum_sav != res.overall_max_saving) {
            std::cerr << "ERROR: witness saving sum mismatch!\n";
            return 1;
        }
    }

    return 0;
}

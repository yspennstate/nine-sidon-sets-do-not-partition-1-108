#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static constexpr int N = 108;

// Weight function w(x) = max(45 - x, 0, x - 64) for x in [1..108]
static inline int weight_pt(int x) {
    int a = 45 - x;
    int b = x - 64;
    return std::max({a, 0, b});
}

static inline int weight_mask(u128 m) {
    int w = 0;
    for (int x = 1; x <= N; ++x) {
        if ((m >> x) & 1) w += weight_pt(x);
    }
    return w;
}

// Direct check of the literal Sidon definition: all sums a+b (a <= b) distinct.
static bool is_sidon_literal(const std::vector<int>& elems) {
    std::array<uint8_t, 2 * N + 2> seen{};
    int k = (int)elems.size();
    for (int i = 0; i < k; ++i) {
        for (int j = i; j < k; ++j) {
            int s = elems[i] + elems[j];
            if (seen[s]) return false;
            seen[s] = 1;
        }
    }
    return true;
}

struct EnumResult {
    std::vector<u128> norm12; // bitmasks in [0..107] with bit 0 set
    std::vector<u128> norm13; // bitmasks in [0..107] with bit 0 set
    u64 nodes_visited = 0;
};

// Method 1: Independent gap-sum-only enumerator.
// Uses ONLY the one-line elementary fact that the remaining rem = 12 - len gaps
// are `rem` distinct positive integers absent from D, so their sum is at least
// the sum of the `rem` smallest positive integers not in D.
// Uses NO 3L bound, NO u_{j(j+1)/2} bound, NO D cap [15] table, NO gap <= 52 bound.
struct GapSumOnlyEnumerator {
    EnumResult res;

    // Sum of the `cnt` smallest positive integers >= 1 whose bit is 0 in d_mask.
    static inline int min_gap_sum(u128 d_mask, int cnt) {
        if (cnt == 0) return 0;
        // bit k of d_mask represents difference k (k >= 1).
        // Shift right by 1 so bit 0 represents difference 1.
        u128 free_bits = ~(d_mask >> 1);
        u64 lo = (u64)free_bits;
        u64 hi = (u64)(free_bits >> 64);
        int sum = 0;
        while (cnt > 0 && lo) {
            int b = __builtin_ctzll(lo);
            lo &= lo - 1;
            sum += (b + 1);
            --cnt;
        }
        while (cnt > 0 && hi) {
            int b = __builtin_ctzll(hi);
            hi &= hi - 1;
            sum += (b + 65);
            --cnt;
        }
        return sum;
    }

    void dfs(int len, int last, u128 p_mask, u128 rev_p, u128 d_mask) {
        res.nodes_visited++;
        if (len == 12) {
            res.norm12.push_back(p_mask);
            for (int y = last + 1; y <= 107; ++y) {
                u128 e_mask = rev_p >> (127 - y);
                if ((d_mask & e_mask) == 0) {
                    res.norm13.push_back(p_mask | (u128(1) << y));
                }
            }
            return;
        }
        int rem = 12 - len; // gaps remaining to reach 12 marks
        if (last + min_gap_sum(d_mask, rem) > 107) return;
        int y_max = 107 - min_gap_sum(d_mask, rem - 1);
        for (int y = last + 1; y <= y_max; ++y) {
            u128 e_mask = rev_p >> (127 - y);
            if ((d_mask & e_mask) == 0) {
                dfs(len + 1, y, p_mask | (u128(1) << y),
                    rev_p | (u128(1) << (127 - y)), d_mask | e_mask);
            }
        }
    }

    EnumResult run() {
        res = {};
        u128 p0 = u128(1) << 0;
        u128 rev0 = u128(1) << 127;
        dfs(1, 0, p0, rev0, 0);
        return res;
    }
};

// Method 2: Paper's exact pruning bounds from Section 4 (lines 159-174).
struct PaperEnumerator {
    // Precompute tables for 15-bit mask of D intersect [1..15]
    // min_span[mask][j] for j in 1..11
    // sum_prev[mask][j] = sum_{i=1}^{j-1} u_i
    std::vector<std::array<int, 12>> min_span;
    std::vector<std::array<int, 12>> sum_prev;
    EnumResult res;

    PaperEnumerator() : min_span(1 << 15), sum_prev(1 << 15) {
        for (int mask = 0; mask < (1 << 15); ++mask) {
            // u[1], u[2], ... are positive integers outside D intersect [1..15]
            // We need up to index j*(j+1)/2 for j=10 -> 55 (and j=11 -> 66 if included)
            int u[70];
            int cnt = 0;
            for (int v = 1; cnt < 68; ++v) {
                if (v <= 15 && ((mask >> (v - 1)) & 1)) continue;
                u[++cnt] = v;
            }
            for (int j = 1; j <= 11; ++j) {
                int s_gaps = 0;
                for (int i = 1; i <= j; ++i) s_gaps += u[i];
                int s_prev = s_gaps - u[j];
                sum_prev[mask][j] = s_prev;

                int s_2j = 0;
                for (int i = 1; i <= 2 * j - 1; ++i) s_2j += u[i];
                int term3 = (s_2j + 2) / 3; // ceil(s_2j / 3)

                int bound = std::max(s_gaps, term3);
                if (j < 11) {
                    int term2 = u[j * (j + 1) / 2];
                    bound = std::max(bound, term2);
                }
                min_span[mask][j] = bound;
            }
        }
    }

    void dfs(int len, int last, u128 p_mask, u128 rev_p, u128 d_mask) {
        res.nodes_visited++;
        if (len == 12) {
            res.norm12.push_back(p_mask);
            // No pruning restrictions when appending 13th mark
            for (int y = last + 1; y <= 107; ++y) {
                u128 e_mask = rev_p >> (127 - y);
                if ((d_mask & e_mask) == 0) {
                    res.norm13.push_back(p_mask | (u128(1) << y));
                }
            }
            return;
        }
        int j = 12 - len;
        int d15 = (int)((d_mask >> 1) & ((1u << 15) - 1));
        if (min_span[d15][j] > 107 - last) return;

        int y_max = std::min(107 - sum_prev[d15][j], last + 52);
        for (int y = last + 1; y <= y_max; ++y) {
            u128 e_mask = rev_p >> (127 - y);
            if ((d_mask & e_mask) == 0) {
                dfs(len + 1, y, p_mask | (u128(1) << y),
                    rev_p | (u128(1) << (127 - y)), d_mask | e_mask);
            }
        }
    }

    EnumResult run() {
        res = {};
        u128 p0 = u128(1) << 0;
        u128 rev0 = u128(1) << 127;
        dfs(1, 0, p0, rev0, 0);
        return res;
    }
};

static std::vector<int> mask_to_vec(u128 m) {
    std::vector<int> v;
    for (int i = 0; i <= 120; ++i) {
        if ((m >> i) & 1) v.push_back(i);
    }
    return v;
}

static u128 vec_to_mask(const std::vector<int>& v) {
    u128 m = 0;
    for (int x : v) m |= (u128(1) << x);
    return m;
}

static u128 reflect_mask(u128 m) {
    u128 r = 0;
    for (int x = 1; x <= N; ++x) {
        if ((m >> x) & 1) r |= (u128(1) << (109 - x));
    }
    return r;
}

// Exhaustive clique enumeration following visit(V, d, z) in Section 4 (no pruning).
struct CliqueStats {
    int n_vertices = 0;
    int max_d = 0;
    std::array<u64, 12> counts{};
    std::array<int, 12> max_saving{};
    std::array<bool, 12> has_d{};
    int overall_max = 0;
    std::vector<int> best_clique_idx; // vertex indices of a witness clique
};

struct CliqueSolver {
    int Vn = 0;
    int W = 0;
    std::vector<int> saving;
    std::vector<std::vector<u64>> n_minus; // adjacency of earlier disjoint vertices
    std::array<std::vector<u64>, 16> scratch;
    CliqueStats st;
    std::vector<int> cur_clique;

    CliqueSolver(const std::vector<u128>& verts, int T) {
        Vn = (int)verts.size();
        W = (Vn + 63) / 64;
        for (auto& s : scratch) s.assign(W, 0);
        saving.resize(Vn);
        for (int i = 0; i < Vn; ++i) {
            saving[i] = T - weight_mask(verts[i]);
            assert(saving[i] > 0);
        }
        n_minus.assign(Vn, std::vector<u64>(W, 0));
        for (int i = 0; i < Vn; ++i) {
            for (int j = 0; j < i; ++j) {
                if ((verts[i] & verts[j]) == 0) {
                    n_minus[i][j >> 6] |= (u64(1) << (j & 63));
                }
            }
        }
    }

    void visit(const u64* cand, int active_words, int d, int z) {
        assert(d < 12);
        st.counts[d]++;
        if (!st.has_d[d] || z > st.max_saving[d]) {
            st.has_d[d] = true;
            st.max_saving[d] = z;
        }
        if (d > st.max_d) st.max_d = d;
        if (z > st.overall_max) {
            st.overall_max = z;
            st.best_clique_idx = cur_clique;
        }

        u64* next_cand = scratch[d + 1].data();
        for (int w = 0; w < active_words; ++w) {
            u64 bits = cand[w];
            while (bits) {
                int b = __builtin_ctzll(bits);
                bits &= bits - 1;
                int v = (w << 6) | b;
                // Intersect cand with n_minus[v]; since n_minus[v] only has bits < v,
                // we only need words 0..w!
                int nw = w + 1;
                int new_active = 0;
                const u64* adj = n_minus[v].data();
                for (int k = 0; k < nw; ++k) {
                    u64 x = cand[k] & adj[k];
                    next_cand[k] = x;
                    if (x) new_active = k + 1;
                }
                cur_clique.push_back(v);
                visit(next_cand, new_active, d + 1, z + saving[v]);
                cur_clique.pop_back();
            }
        }
    }

    CliqueStats run() {
        st = {};
        st.n_vertices = Vn;
        if (Vn == 0) {
            st.counts[0] = 1;
            st.has_d[0] = true;
            st.max_saving[0] = 0;
            return st;
        }
        std::fill(scratch[0].begin(), scratch[0].end(), ~u64(0));
        if (Vn % 64 != 0) {
            scratch[0][W - 1] = (u64(1) << (Vn % 64)) - 1;
        }
        visit(scratch[0].data(), W, 0, 0);
        return st;
    }
};

static void print_vec(const std::vector<int>& v) {
    std::cout << "{";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) std::cout << ",";
        std::cout << v[i];
    }
    std::cout << "}";
}

int main() {
    std::cout << std::unitbuf;
    auto t0 = std::chrono::steady_clock::now();

    // 0. Basic weight checks
    int total_w = 0;
    for (int x = 1; x <= N; ++x) total_w += weight_pt(x);
    std::cout << "w([108]) = " << total_w << " (expected 1980)\n";
    assert(total_w == 1980);
    for (int x = 1; x <= N; ++x) {
        assert(weight_pt(x) == weight_pt(109 - x));
    }

    // Check pairwise weight bound w(a)+w(b) >= b-a-19 for all 1 <= a < b <= 108
    for (int a = 1; a <= N; ++a) {
        for (int b = a + 1; b <= N; ++b) {
            assert(weight_pt(a) + weight_pt(b) >= b - a - 19);
        }
    }
    std::cout << "Verified w(x) reflection symmetry and w(a)+w(b) >= b-a-19.\n";

    // 1. Run BOTH enumerators and compare exact outputs
    auto t1 = std::chrono::steady_clock::now();
    PaperEnumerator pe;
    EnumResult res_paper = pe.run();
    auto t2 = std::chrono::steady_clock::now();
    std::cout << "PaperEnumerator:  norm12=" << res_paper.norm12.size()
              << ", norm13=" << res_paper.norm13.size()
              << ", nodes=" << res_paper.nodes_visited
              << ", time=" << std::chrono::duration<double>(t2 - t1).count() << "s\n";

    GapSumOnlyEnumerator ge;
    EnumResult res_gap = ge.run();
    auto t3 = std::chrono::steady_clock::now();
    std::cout << "GapSumOnlyEnum:   norm12=" << res_gap.norm12.size()
              << ", norm13=" << res_gap.norm13.size()
              << ", nodes=" << res_gap.nodes_visited
              << ", time=" << std::chrono::duration<double>(t3 - t2).count() << "s\n";

    assert(res_paper.norm12 == res_gap.norm12);
    assert(res_paper.norm13 == res_gap.norm13);
    assert(res_paper.norm12.size() == 484412);
    assert(res_paper.norm13.size() == 2);
    std::cout << "EXACT MATCH between PaperEnumerator and GapSumOnlyEnumerator!\n";

    // Also verify reflection closure of norm12: for each normalized tuple P with max x, x - P is also in norm12
    {
        auto sorted12 = res_paper.norm12;
        std::sort(sorted12.begin(), sorted12.end());
        assert(std::adjacent_find(sorted12.begin(), sorted12.end()) == sorted12.end());
        for (u128 m : sorted12) {
            int max_mark = (m >> 64) ? (127 - __builtin_clzll((u64)(m >> 64)))
                                     : (63 - __builtin_clzll((u64)m));
            u128 rev = 0;
            for (int x = 0; x <= max_mark; ++x) {
                if ((m >> x) & 1) rev |= (u128(1) << (max_mark - x));
            }
            assert(std::binary_search(sorted12.begin(), sorted12.end(), rev));
        }
        std::cout << "Verified reflection closure of all 484,412 normalized 12-mark tuples.\n";
    }

    // Also verify every single normalized 12-mark and 13-mark set satisfies the literal sum definition
    for (u128 m : res_paper.norm12) {
        auto v = mask_to_vec(m);
        assert(v.size() == 12 && v.front() == 0 && v.back() <= 107);
        assert(is_sidon_literal(v));
    }
    for (u128 m : res_paper.norm13) {
        auto v = mask_to_vec(m);
        assert(v.size() == 13 && v.front() == 0 && v.back() <= 107);
        assert(is_sidon_literal(v));
    }
    std::cout << "Verified all 484,412 12-mark and 2 13-mark normalized sets against literal sum-distinct Sidon definition.\n";

    // 2. Generate all translated 12-element and 13-element Sidon subsets of [108]
    std::vector<u128> sets12;
    sets12.reserve(1213118);
    int min_w12 = 1e9;
    for (u128 m : res_paper.norm12) {
        int max_mark = 127 - __builtin_clzll((u64)(m >> 64));
        if ((m >> 64) == 0) max_mark = 63 - __builtin_clzll((u64)m);
        for (int h = 1; h <= N - max_mark; ++h) {
            u128 s = m << h;
            sets12.push_back(s);
            int w = weight_mask(s);
            if (w < min_w12) min_w12 = w;
        }
    }
    std::cout << "Total translated 12-element Sidon sets in [108]: " << sets12.size()
              << " (expected 1213118), min weight = " << min_w12 << " (expected 201)\n";
    assert(sets12.size() == 1213118);
    assert(min_w12 == 201);

    // Check uniqueness of sets12
    {
        auto tmp = sets12;
        std::sort(tmp.begin(), tmp.end());
        assert(std::adjacent_find(tmp.begin(), tmp.end()) == tmp.end());
    }

    // Translated 13-element sets
    std::vector<u128> sets13;
    for (u128 m : res_paper.norm13) {
        int max_mark = 127 - __builtin_clzll((u64)(m >> 64));
        if ((m >> 64) == 0) max_mark = 63 - __builtin_clzll((u64)m);
        for (int h = 1; h <= N - max_mark; ++h) {
            sets13.push_back(m << h);
        }
    }
    std::cout << "Total translated 13-element Sidon sets in [108]: " << sets13.size() << "\n";
    assert(sets13.size() == 4);
    for (size_t i = 0; i < sets13.size(); ++i) {
        auto v = mask_to_vec(sets13[i]);
        std::cout << "  S13[" << i << "] (w=" << weight_mask(sets13[i]) << "): ";
        print_vec(v);
        std::cout << "\n";
        assert(weight_mask(sets13[i]) == 321);
        assert(is_sidon_literal(v));
        // Check no 14th element in [108] can be added
        for (int x = 1; x <= N; ++x) {
            if ((sets13[i] >> x) & 1) continue;
            auto v14 = v;
            v14.push_back(x);
            assert(!is_sidon_literal(v14));
        }
    }

    // Define exact A, B, A+1, B+1 from the paper
    u128 A  = vec_to_mask({1,8,9,18,22,37,48,64,70,82,102,105,107});
    u128 B  = vec_to_mask({1,3,6,26,38,44,60,71,86,90,99,100,107});
    u128 A1 = A << 1;
    u128 B1 = B << 1;
    std::vector<u128> expected13 = {A, B, A1, B1};
    {
        auto s1 = sets13, s2 = expected13;
        std::sort(s1.begin(), s1.end());
        std::sort(s2.begin(), s2.end());
        assert(s1 == s2);
    }
    assert(reflect_mask(A) == B1);
    assert(reflect_mask(B) == A1);
    assert(reflect_mask(A1) == B);
    assert(reflect_mask(B1) == A);

    // Check disjoint pairs among {A, B, A+1, B+1}
    const char* names13[4] = {"A", "B", "A+1", "B+1"};
    std::cout << "Disjoint pairs among 13-element Sidon sets: ";
    int disj_pairs = 0;
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            if ((expected13[i] & expected13[j]) == 0) {
                std::cout << "{" << names13[i] << ", " << names13[j] << "} ";
                disj_pairs++;
                assert((i == 0 && j == 3)); // only {A, B+1}
            }
        }
    }
    std::cout << "(count=" << disj_pairs << ")\n";
    assert(disj_pairs == 1);

    // 3. Clique verification for all 4 table rows PLUS reflected cases A+1 and B+1
    struct CaseSpec {
        std::string name;
        u128 R;
        int t;
        int k;
        int T;
        int exp_L;
        int exp_M;
    };
    std::vector<CaseSpec> cases = {
        {"empty",     0,       0, 9, 241, 1860, 188},
        {"A",         A,       1, 7, 260, 3358, 215},
        {"B",         B,       1, 7, 260, 3460, 227},
        {"A+1",       A1,      1, 7, 260, 3460, 227}, // reflected B
        {"B+1",       B1,      1, 7, 260, 3358, 215}, // reflected A
        {"A u (B+1)", A | B1,  2, 5, 270,  544, 153},
    };

    for (const auto& c : cases) {
        auto tc0 = std::chrono::steady_clock::now();
        std::vector<u128> L;
        for (u128 s : sets12) {
            if ((s & c.R) == 0 && weight_mask(s) < c.T) {
                L.push_back(s);
            }
        }
        assert((int)L.size() == c.exp_L);

        // Run with natural ordering
        CliqueSolver solver1(L, c.T);
        CliqueStats st1 = solver1.run();

        // Cross-check with reversed ordering (tests ordering-invariance of visit)
        std::vector<u128> L_rev(L.rbegin(), L.rend());
        CliqueSolver solver2(L_rev, c.T);
        CliqueStats st2 = solver2.run();

        assert(st1.counts == st2.counts);
        assert(st1.max_saving == st2.max_saving);
        assert(st1.has_d == st2.has_d);
        assert(st1.overall_max == st2.overall_max);
        assert(st1.overall_max == c.exp_M);
        assert(st1.max_d <= 6);

        // Verify witness clique achieving M(U, T)
        u128 used = c.R;
        int check_saving = 0;
        for (int idx : st1.best_clique_idx) {
            assert((used & L[idx]) == 0);
            used |= L[idx];
            check_saving += c.T - weight_mask(L[idx]);
        }
        assert(check_saving == st1.overall_max);

        int lb = c.k * c.T - st1.overall_max;
        int budget = 1980 - 393 * c.t;
        assert(lb > budget);

        auto tc1 = std::chrono::steady_clock::now();
        std::cout << "\nCase R=" << c.name
                  << " | |L|=" << L.size()
                  << " | M=" << st1.overall_max
                  << " | kT-M=" << lb << " > budget=" << budget
                  << " (" << std::chrono::duration<double>(tc1 - tc0).count() << "s)\n";
        std::cout << "  d:      ";
        for (int d = 0; d <= 7; ++d) std::cout << d << "\t";
        std::cout << "\n  max_z:  ";
        for (int d = 0; d <= 7; ++d) {
            if (st1.has_d[d]) std::cout << st1.max_saving[d] << "\t";
            else std::cout << "-\t";
        }
        std::cout << "\n  counts: ";
        for (int d = 0; d <= 7; ++d) std::cout << st1.counts[d] << "\t";
        std::cout << "\n";
    }

    auto t_end = std::chrono::steady_clock::now();
    std::cout << "\nALL CHECKS PASSED in "
              << std::chrono::duration<double>(t_end - t0).count() << "s!\n";
    return 0;
}

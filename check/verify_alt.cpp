// Completely independent second verification of the main theorem:
// 1. Enumerates normalized 12-mark and 13-mark rulers using the exact recurrence and
//    available-length pruning of Section 4 of PAPER.tex (independent of G(k) optimal spans).
// 2. Verifies every emitted ruler directly by pair-sum distinctness and computes SHA-256.
// 3. Performs an independent ordered-prefix exact-cover proof (no clique graph, no threshold T)
//    ruling out k pairwise disjoint 12-element Sidon sets within budget B for all six cases
//    R in {empty, A, B, A+1, B+1, A u (B+1)} under BOTH the conservative budget 1980-393t
//    and the tighter optimal-span budget 1980-399t.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using u128 = unsigned __int128;
using u64 = uint64_t;
using u32 = uint32_t;
using u8 = uint8_t;

// Minimal SHA-256
struct SHA256 {
    u32 state[8];
    u64 bitlen;
    u8 data[64];
    size_t datalen;
    static inline u32 rotr(u32 x, u32 n) { return (x >> n) | (x << (32 - n)); }
    void init() {
        state[0]=0x6a09e667; state[1]=0xbb67ae85; state[2]=0x3c6ef372; state[3]=0xa54ff53a;
        state[4]=0x510e527f; state[5]=0x9b05688c; state[6]=0x1f83d9ab; state[7]=0x5be0cd19;
        bitlen=0; datalen=0;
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
        for (int i=0;i<16;++i) m[i]=(u32(data[4*i])<<24)|(u32(data[4*i+1])<<16)|(u32(data[4*i+2])<<8)|u32(data[4*i+3]);
        for (int i=16;i<64;++i) m[i]=m[i-16]+(rotr(m[i-15],7)^rotr(m[i-15],18)^(m[i-15]>>3))+m[i-7]+(rotr(m[i-2],17)^rotr(m[i-2],19)^(m[i-2]>>10));
        u32 a=state[0],b=state[1],c=state[2],d=state[3],e=state[4],f=state[5],g=state[6],h=state[7];
        for (int i=0;i<64;++i) {
            u32 t1=h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^((~e)&g))+k[i]+m[i];
            u32 t2=(rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c));
            h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        state[0]+=a; state[1]+=b; state[2]+=c; state[3]+=d;
        state[4]+=e; state[5]+=f; state[6]+=g; state[7]+=h;
    }
    void update(const u8* buf, size_t len) {
        for (size_t i=0;i<len;++i) {
            data[datalen++]=buf[i];
            if (datalen==64) { transform(); bitlen+=512; datalen=0; }
        }
    }
    std::string final_hex() {
        size_t i=datalen; data[i++]=0x80;
        if (datalen<56) { while (i<56) data[i++]=0; }
        else { while (i<64) data[i++]=0; transform(); std::memset(data,0,56); }
        bitlen += u64(datalen)*8;
        for (int j=0;j<8;++j) data[63-j]=u8(bitlen>>(8*j));
        transform();
        std::ostringstream oss; oss<<std::hex<<std::setfill('0');
        for (int j=0;j<8;++j) oss<<std::setw(8)<<state[j];
        return oss.str();
    }
};

// Precomputed table for Section 4 pruning:
// mask in [0, 32767] represents D cap [15] (bit (d-1) set iff d in D for 1 <= d <= 15).
// min_span[j][mask] = max(sum_{i=1}^j u_i, u_{j(j+1)/2} [if j<=10], ceil((1/3) sum_{i=1}^{2j-1} u_i))
// next_rem[j][mask] = sum_{i=1}^{j-1} u_i (empty sum = 0 for j=1)
static int min_span_tbl[12][32768];
static int next_rem_tbl[12][32768];

void build_pruning_tables() {
    for (int mask = 0; mask < 32768; ++mask) {
        int u[71];
        int cnt = 0;
        for (int val = 1; cnt < 70; ++val) {
            if (val <= 15 && ((mask >> (val - 1)) & 1)) continue;
            u[++cnt] = val; // 1-indexed u_1 < u_2 < ...
        }
        for (int j = 1; j <= 11; ++j) {
            int sum_j = 0;
            for (int i = 1; i <= j; ++i) sum_j += u[i];
            int order_stat = (j <= 10) ? u[j * (j + 1) / 2] : 0;
            int sum_2j1 = 0;
            for (int i = 1; i <= 2 * j - 1; ++i) sum_2j1 += u[i];
            int third = (sum_2j1 + 2) / 3;
            min_span_tbl[j][mask] = std::max({sum_j, order_stat, third});

            int rem = 0;
            for (int i = 1; i <= j - 1; ++i) rem += u[i];
            next_rem_tbl[j][mask] = rem;
        }
    }
}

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

static inline int weight_point(int x) {
    return std::max({45 - x, 0, x - 64});
}

struct SetItem {
    u128 mask;
    int w;
    std::array<u8, 12> pts;
};

// Ordered-prefix exact-cover proof:
// Lists all S in F(U) sorted by nondecreasing w(S).
// Recursively searches for k pairwise disjoint sets of total weight <= B.
// At depth d with r = k - d remaining sets and remaining budget B_rem,
// the earliest remaining set in nondecreasing weight order must satisfy w(S) <= floor(B_rem / r).
std::vector<u64> run_ordered_prefix_search(const std::vector<SetItem>& sorted_sets, int k, int budget) {
    std::vector<u64> counts(k + 1, 0);
    int N = (int)sorted_sets.size();
    // Prefix index lookup by weight: upper_idx[W] = number of sets with w <= W
    int max_w = sorted_sets.empty() ? 0 : sorted_sets.back().w;
    std::vector<int> upper_idx(max_w + 1, 0);
    int p = 0;
    for (int w = 0; w <= max_w; ++w) {
        while (p < N && sorted_sets[p].w <= w) ++p;
        upper_idx[w] = p;
    }

    auto dfs = [&](auto& self, int depth, int start_idx, int rem_budget, u128 used_mask) -> void {
        counts[depth]++;
        if (depth == k) return;
        int r = k - depth;
        int max_first_w = rem_budget / r; // floor since rem_budget >= 0, r >= 1
        if (max_first_w < 0) return;
        int lim = (max_first_w >= max_w) ? N : upper_idx[max_first_w];
        for (int i = start_idx; i < lim; ++i) {
            if ((sorted_sets[i].mask & used_mask) == 0) {
                self(self, depth + 1, i + 1, rem_budget - sorted_sets[i].w, used_mask | sorted_sets[i].mask);
            }
        }
    };

    dfs(dfs, 0, 0, budget, u128(0));
    return counts;
}

static u128 make_mask(const std::vector<int>& pts) {
    u128 m = 0;
    for (int x : pts) m |= (u128(1) << x);
    return m;
}

int main() {
    build_pruning_tables();

    std::vector<std::array<u8, 12>> norm12;
    std::vector<std::array<u8, 13>> norm13;
    norm12.reserve(500000);

    u8 P[13];
    P[0] = 0;

    // Exact Section 4 recurrence (using P explicitly and difference array/mask)
    auto extend = [&](auto& self, int len, u128 D) -> void {
        int x = P[len - 1];
        if (len == 12) {
            std::array<u8, 12> arr;
            for (int i = 0; i < 12; ++i) arr[i] = P[i];
            norm12.push_back(arr);
            // Extend to 13 without pruning
            for (int y = x + 1; y <= 107; ++y) {
                u128 E = 0;
                for (int i = 0; i < 12; ++i) E |= (u128(1) << (y - P[i]));
                if ((E & D) == 0) {
                    std::array<u8, 13> a13;
                    for (int i = 0; i < 12; ++i) a13[i] = P[i];
                    a13[12] = u8(y);
                    norm13.push_back(a13);
                }
            }
            return;
        }
        int j = 12 - len;
        int d15 = int((D >> 1) & u128(0x7FFF));
        if (min_span_tbl[j][d15] > 107 - x) return;
        int y_hi = std::min(107 - next_rem_tbl[j][d15], x + 52);
        for (int y = x + 1; y <= y_hi; ++y) {
            u128 E = 0;
            for (int i = 0; i < len; ++i) E |= (u128(1) << (y - P[i]));
            if ((E & D) == 0) {
                P[len] = u8(y);
                self(self, len + 1, D | E);
            }
        }
    };

    extend(extend, 1, u128(0));

    std::cout << "=== Independent Alternative Verification (Section 4 Pruning + Ordered Prefix Proof) ===\n";
    std::cout << "Normalized 12-mark tuples: " << norm12.size() << "\n";
    std::cout << "Normalized 13-mark tuples: " << norm13.size() << "\n";

    SHA256 sha;
    sha.init();
    u64 total_translated = 0;
    for (size_t i = 0; i < norm12.size(); ++i) {
        if (!check_sidon_by_sums(norm12[i].data(), 12)) {
            std::cerr << "FAIL: non-Sidon 12-tuple!\n";
            return 1;
        }
        if (i > 0 && !(norm12[i - 1] < norm12[i])) {
            std::cerr << "FAIL: order violation!\n";
            return 1;
        }
        sha.update(norm12[i].data(), 12);
        total_translated += (108 - int(norm12[i][11]));
    }
    std::cout << "Translated 12-element sets in [108]: " << total_translated << "\n";
    std::cout << "SHA-256: " << sha.final_hex() << "\n";

    for (const auto& a13 : norm13) {
        if (!check_sidon_by_sums(a13.data(), 13)) {
            std::cerr << "FAIL: non-Sidon 13-tuple!\n";
            return 1;
        }
    }

    // Build all 1,213,118 translated 12-element sets sorted by weight
    std::vector<SetItem> all_sets;
    all_sets.reserve(total_translated);
    for (const auto& r : norm12) {
        int span = r[11];
        for (int h = 1; h <= 108 - span; ++h) {
            SetItem it;
            it.mask = 0;
            it.w = 0;
            for (int i = 0; i < 12; ++i) {
                int p = int(r[i]) + h;
                it.pts[i] = u8(p);
                it.mask |= (u128(1) << p);
                it.w += weight_point(p);
            }
            all_sets.push_back(it);
        }
    }
    std::sort(all_sets.begin(), all_sets.end(), [](const SetItem& a, const SetItem& b) {
        if (a.w != b.w) return a.w < b.w;
        return a.pts < b.pts;
    });

    std::vector<int> A_pts = {1,8,9,18,22,37,48,64,70,82,102,105,107};
    std::vector<int> B_pts = {1,3,6,26,38,44,60,71,86,90,99,100,107};
    auto shift_vec = [](std::vector<int> v, int d) { for (int& x : v) x += d; return v; };
    u128 mA0 = make_mask(A_pts), mA1 = make_mask(shift_vec(A_pts, 1));
    u128 mB0 = make_mask(B_pts), mB1 = make_mask(shift_vec(B_pts, 1));

    struct Case {
        std::string name;
        u128 R_mask;
        int k;
        int budget_tight;       // using w(11-set) >= 78 (from G(11)=72, G(9)=44, G(7)=25)
        int budget_paper;       // using w(11-set) >= 72 (from paper's elementary span bound)
    };
    std::vector<Case> cases = {
        {"empty",     u128(0),   9, 1980, 1980},
        {"A",         mA0,       7, 1581, 1587},
        {"B",         mB0,       7, 1581, 1587},
        {"A+1",       mA1,       7, 1581, 1587},
        {"B+1",       mB1,       7, 1581, 1587},
        {"A u (B+1)", mA0 | mB1, 5, 1182, 1194},
    };

    std::cout << "\n--- Ordered-Prefix Exact-Cover Search (No Clique Graph) ---\n";
    for (const auto& cs : cases) {
        std::vector<SetItem> sub;
        for (const auto& it : all_sets) {
            if ((it.mask & cs.R_mask) == 0) sub.push_back(it);
        }
        auto run_and_print = [&](const char* label, int budget) {
            auto cnts = run_ordered_prefix_search(sub, cs.k, budget);
            std::cout << "  R=" << cs.name << " [" << label << " B=" << budget << ", k=" << cs.k
                      << ", |F(U)|=" << sub.size() << "]: prefix counts = [";
            for (int d = 0; d <= cs.k; ++d) std::cout << (d ? ", " : "") << cnts[d];
            std::cout << "]\n";
            if (cnts[cs.k] != 0) {
                std::cerr << "ERROR: FOUND FEASIBLE FAMILY?!\n";
                std::exit(1);
            }
        };
        run_and_print("tight", cs.budget_tight);
        if (cs.budget_paper != cs.budget_tight) {
            run_and_print("paper", cs.budget_paper);
        }
    }
    return 0;
}

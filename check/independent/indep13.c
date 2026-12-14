/* Independent check of the equal-size row.
   Written from the paper's definitions only, not from the authors' code.
   w(x) = max(45-x, 0, x-64) on [108]; F = 12-element Sidon subsets of [108];
   L = {S in F : w(S) < T}; saving(S) = T - w(S);
   M = max total saving over pairwise-disjoint subfamilies of L.
   Paper: |L| = 1860, M = 188 at T = 241; also |F| = 1,213,118 (full count, no weight cut). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define N 108
#define K 13
typedef unsigned __int128 u128;

static int T = 241;
static int wt[N + 1];
static long long full_count = 0;
static int pts[K];
static int nL = 0, capL = 0;
static u128 *Lmask; static int *Lw;
static int do_full = 0; static int first_a = 0; static FILE *dump;

static void dfs(int depth, int start, u128 diffs, int w) {
    if (depth == K) {
        full_count++;
        if (w < T) {
            if (nL == capL) { capL = capL ? 2 * capL : 4096;
                Lmask = realloc(Lmask, capL * sizeof(u128)); Lw = realloc(Lw, capL * sizeof(int)); }
            u128 m = 0; for (int i = 0; i < K; i++) m |= (u128)1 << pts[i];
            Lmask[nL] = m; Lw[nL] = w; nL++;
            if (dump) { for (int i = 0; i < K; i++) fprintf(dump, "%d ", pts[i]); fprintf(dump, "%d\n", w); }
        }
        return;
    }
    /* need K-depth more points in [start, N] */
    /* Golomb lengths: a Sidon set of r points has span >= G[r]. The new point x and the
       K-depth-1 points still to come form a Sidon set of K-depth points, so x + G[K-depth] <= N. */
    static const int G[14] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106};
    int lo = start, hi = N - G[K - depth];
    if (depth == 0) { lo = first_a; hi = first_a; }
    for (int x = lo; x <= hi; x++) {
        int nw = w + wt[x];
        if (!do_full && nw >= T) continue;   /* weights >= 0, so pruning by partial weight is exact */
        u128 nd = diffs; int ok = 1;
        for (int i = 0; i < depth; i++) {
            int d = x - pts[i];
            u128 b = (u128)1 << d;
            if (nd & b) { ok = 0; break; }
            nd |= b;
        }
        if (!ok) continue;
        pts[depth] = x;
        dfs(depth + 1, x + 1, nd, nw);
    }
}

/* max-weight clique in the disjointness graph, exhaustive branch and bound */
static int W64;
static uint64_t *adj;   /* nL x W64 bitsets */
static int *sav, best = 0;
static long long nodes = 0;
static void clq(uint64_t *cand, int cur) {
    nodes++;
    if (cur > best) best = cur;
    /* bound: cur + sum of savings of candidates (all candidates, valid upper bound) */
    int ub = cur;
    for (int j = 0; j < W64; j++) { uint64_t c = cand[j]; while (c) { int b = __builtin_ctzll(c); c &= c - 1; ub += sav[j * 64 + b]; } }
    if (ub <= best) return;
    uint64_t *nc = malloc(W64 * 8);
    for (int j = 0; j < W64; j++) {
        while (cand[j]) {
            int b = __builtin_ctzll(cand[j]); int v = j * 64 + b;
            cand[j] &= cand[j] - 1;
            for (int t = 0; t < W64; t++) nc[t] = cand[t] & adj[(size_t)v * W64 + t];
            clq(nc, cur + sav[v]);
            /* re-bound after removing v */
            int ub2 = cur;
            for (int t = 0; t < W64; t++) { uint64_t c = cand[t]; while (c) { int bb = __builtin_ctzll(c); c &= c - 1; ub2 += sav[t * 64 + bb]; } }
            if (ub2 <= best) { free(nc); return; }
        }
    }
    free(nc);
}

int main(int argc, char **argv) {
    if (argc > 1) T = atoi(argv[1]);
    if (argc > 2) do_full = atoi(argv[2]);
    if (argc > 3) { first_a = atoi(argv[3]); dump = stdout; }
    long long sumw = 0;
    for (int x = 1; x <= N; x++) { int a = 45 - x, b = x - 64; int m = a > b ? a : b; wt[x] = m > 0 ? m : 0; sumw += wt[x]; }
    if (first_a) { dfs(0, 1, 0, 0); fprintf(stderr, "a=%d count=%lld L=%d\n", first_a, full_count, nL); return 0; }
    printf("w([108]) = %lld\n", sumw);
    dfs(0, 1, 0, 0);
    if (do_full) printf("|F| (all 12-Sidon subsets of [108]) = %lld\n", full_count);
    printf("T = %d  |L| = %d\n", T, nL);
    int minw = 1 << 30; for (int i = 0; i < nL; i++) if (Lw[i] < minw) minw = Lw[i];
    printf("min weight in L = %d\n", minw);
    /* sort L by saving descending (simple insertion via index sort) */
    int *ord = malloc(nL * sizeof(int)); for (int i = 0; i < nL; i++) ord[i] = i;
    for (int i = 1; i < nL; i++) { int v = ord[i], j = i - 1; while (j >= 0 && Lw[ord[j]] > Lw[v]) { ord[j + 1] = ord[j]; j--; } ord[j + 1] = v; }
    W64 = (nL + 63) / 64;
    adj = calloc((size_t)nL * W64, 8); sav = malloc(nL * sizeof(int));
    for (int i = 0; i < nL; i++) sav[i] = T - Lw[ord[i]];
    long long edges = 0;
    for (int i = 0; i < nL; i++) for (int j = i + 1; j < nL; j++)
        if ((Lmask[ord[i]] & Lmask[ord[j]]) == 0) { adj[(size_t)i * W64 + j / 64] |= 1ULL << (j % 64); edges++; }
    /* candidates of v are only later vertices (j > i): standard ordered clique search */
    printf("disjoint pairs = %lld\n", edges);
    uint64_t *cand = calloc(W64, 8);
    for (int i = 0; i < nL; i++) cand[i / 64] |= 1ULL << (i % 64);
    clq(cand, 0);
    printf("M = %d  (search nodes %lld)\n", best, nodes);
    printf("9*T - M = %d vs w([108]) = %lld\n", 9 * T - best, sumw);
    return 0;
}

/* Max total saving T - w(S) over pairwise-disjoint sets read from stdin (lines: 12 points then weight).
   Exhaustive branch and bound. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int n = 0, W64, best = 0, *sav; static uint64_t *adj; static long long nodes = 0;
static int bound(const uint64_t *c, int cur) { int ub = cur; for (int j = 0; j < W64; j++) { uint64_t x = c[j]; while (x) { ub += sav[j * 64 + __builtin_ctzll(x)]; x &= x - 1; } } return ub; }
static void clq(uint64_t *cand, int cur) {
    nodes++; if (cur > best) best = cur;
    if (bound(cand, cur) <= best) return;
    uint64_t *nc = malloc(W64 * 8);
    for (int j = 0; j < W64; j++) while (cand[j]) {
        int v = j * 64 + __builtin_ctzll(cand[j]); cand[j] &= cand[j] - 1;
        for (int t = 0; t < W64; t++) nc[t] = cand[t] & adj[(size_t)v * W64 + t];
        clq(nc, cur + sav[v]);
        if (bound(cand, cur) <= best) { free(nc); return; }
    }
    free(nc);
}
int main(int argc, char **argv) {
    int T = argc > 1 ? atoi(argv[1]) : 241;
    u128 R = 0; /* argv[2]: comma list of excluded points (the union of 13-classes) */
    if (argc > 2) { char *q = argv[2]; while (*q) { int v = strtol(q, &q, 10); if (v > 0) R |= (u128)1 << v; if (*q == ',') q++; else if (*q) q++; } }
    int cap = 1 << 16; u128 *m = malloc(cap * sizeof(u128)); int *w = malloc(cap * sizeof(int));
    int p[12], ww;
    while (scanf("%d %d %d %d %d %d %d %d %d %d %d %d %d", &p[0],&p[1],&p[2],&p[3],&p[4],&p[5],&p[6],&p[7],&p[8],&p[9],&p[10],&p[11],&ww) == 13) {
        if (n == cap) { cap *= 2; m = realloc(m, cap * sizeof(u128)); w = realloc(w, cap * sizeof(int)); }
        u128 x = 0; for (int i = 0; i < 12; i++) x |= (u128)1 << p[i];
        if ((x & R) || ww >= T) continue;
        m[n] = x; w[n] = ww; n++;
    }
    /* order by saving descending */
    int *o = malloc(n * sizeof(int)); for (int i = 0; i < n; i++) o[i] = i;
    for (int i = 1; i < n; i++) { int v = o[i], j = i - 1; while (j >= 0 && w[o[j]] > w[v]) { o[j + 1] = o[j]; j--; } o[j + 1] = v; }
    W64 = (n + 63) / 64; adj = calloc((size_t)n * W64, 8); sav = malloc(n * sizeof(int));
    long long e = 0; int minw = 1 << 30, pos = 0;
    for (int i = 0; i < n; i++) { sav[i] = T - w[o[i]]; if (w[o[i]] < minw) minw = w[o[i]]; if (sav[i] > 0) pos++; }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!(m[o[i]] & m[o[j]])) { adj[(size_t)i * W64 + j / 64] |= 1ULL << (j % 64); e++; }
    uint64_t *c = calloc(W64, 8); for (int i = 0; i < n; i++) c[i / 64] |= 1ULL << (i % 64);
    clq(c, 0);
    printf("T=%d sets=%d positive_saving=%d min_w=%d disjoint_pairs=%lld M=%d nodes=%lld 9T-M=%d\n", T, n, pos, minw, e, best, nodes, 9 * T - best);
    return 0;
}

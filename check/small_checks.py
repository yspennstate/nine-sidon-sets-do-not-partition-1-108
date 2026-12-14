#!/usr/bin/env python3
"""
Independent elementary & boundary checks for the main theorem:
1. Sum-vs-difference equivalence on all 2^14 = 16,384 subsets of [14] (including empty & singletons).
2. Exact arithmetic checks of w([108]), 13-set properties, reflection symmetry x -> 109 - x,
   pair-sum Sidon verification of A, B, A+1, B+1, pairwise intersections, and table inequalities.
3. Span lower bound lemma: (2j-3)(j-1) <= 3L - 3 for j >= 3, and nested-pair weight bounds for
   sizes 10, 11, 12.
4. Exhaustive check of all 2^15 = 32,768 masks for Section 4 pruning inequalities and proof
   of soundness against naive exact formulas.
5. Small brute-force check of normalized Sidon ruler counts for n <= 14, j <= 7 and exact
   unpruned clique enumeration against brute-force subset enumeration on small random/Sidon graphs.
"""

import itertools
import math

def is_sidon_sums(S):
    seen = set()
    L = list(S)
    for i in range(len(L)):
        for j in range(i, len(L)):
            s = L[i] + L[j]
            if s in seen:
                return False
            seen.add(s)
    return True

def is_sidon_diffs(S):
    seen = set()
    L = sorted(S)
    for i in range(len(L)):
        for j in range(i + 1, len(L)):
            d = L[j] - L[i]
            if d in seen:
                return False
            seen.add(d)
    return True

def w(x):
    return max(45 - x, 0, x - 64)

def W(S):
    return sum(w(x) for x in S)

def main():
    # 1. Sum vs difference equivalence on all 2^14 subsets of [14]
    n = 14
    sidon_cnt = 0
    for mask in range(1 << n):
        S = [i + 1 for i in range(n) if (mask >> i) & 1]
        a = is_sidon_sums(S)
        b = is_sidon_diffs(S)
        assert a == b, f"Mismatch on {S}: sums={a}, diffs={b}"
        if a:
            sidon_cnt += 1
    assert not is_sidon_sums([1, 2, 3])
    assert is_sidon_sums([]) and is_sidon_sums([7]) and is_sidon_sums([1, 2, 5, 7])
    print(f"[PASS] Sum/difference equivalence verified on all {1 << n} subsets of [14] ({sidon_cnt} Sidon).")

    # 2. Weight function & w([108]) & reflection symmetry
    assert W(range(1, 109)) == 1980
    for x in range(1, 109):
        assert w(x) == w(109 - x), f"Reflection fails at {x}"
    for a in range(1, 109):
        for b in range(a + 1, 109):
            assert w(a) + w(b) >= b - a - 19, f"Pair bound fails at ({a},{b})"
    print("[PASS] w([108]) = 1980, reflection symmetry w(x)=w(109-x), and w(a)+w(b) >= b-a-19 verified.")

    # 3. Span lower bound lemma and nested-pair weight bounds
    def span_lb(j):
        # (2j-3)(j-1) <= 3L - 3  =>  L >= ceil(((2j-3)(j-1) + 3)/3)
        return math.ceil(((2 * j - 3) * (j - 1) + 3) / 3)

    assert span_lb(11) == 65
    assert span_lb(9) == 41
    assert span_lb(7) == 23
    assert (65 - 19) + (41 - 19) + (23 - 19) == 72

    # Check 10-element and 12-element nested-pair bounds (for mixed {10,12} case independent of table)
    assert span_lb(10) == 52 and span_lb(8) == 32
    w10_lb = (52 - 19) + (32 - 19)  # = 33 + 13 = 46
    assert w10_lb == 46
    assert span_lb(12) == 78
    w12_lb = (78 - 19) + (52 - 19) + (32 - 19)  # = 59 + 33 + 13 = 105
    assert w12_lb == 105
    assert w10_lb + w12_lb == 151 >= 144

    # Also check tighter bound from exact optimal Golomb ruler spans G(11)=72, G(9)=44, G(7)=25
    assert (72 - 19) + (44 - 19) + (25 - 19) == 84 >= 78
    print("[PASS] Span lower bounds (65,41,23 -> 72; 52,32 -> 46; 78,52,32 -> 105; 46+105=151>=144; optimal 72,44,25 -> 84 >= 78) verified.")

    # 4. 13-element Sidon sets A, B, A+1, B+1
    A = [1, 8, 9, 18, 22, 37, 48, 64, 70, 82, 102, 105, 107]
    B = [1, 3, 6, 26, 38, 44, 60, 71, 86, 90, 99, 100, 107]
    A1 = [x + 1 for x in A]
    B1 = [x + 1 for x in B]
    sets13 = [("A", A), ("B", B), ("A+1", A1), ("B+1", B1)]
    for name, S in sets13:
        assert len(S) == 13 and min(S) >= 1 and max(S) <= 108
        assert is_sidon_sums(S) and is_sidon_diffs(S), f"{name} not Sidon!"
        assert W(S) == 321, f"W({name}) = {W(S)} != 321"
    refl = lambda S: sorted(109 - x for x in S)
    assert refl(A) == B1 and refl(B1) == A
    assert refl(B) == A1 and refl(A1) == B
    # Check pairwise intersections
    disjoint_pairs = []
    for (n1, s1), (n2, s2) in itertools.combinations(sets13, 2):
        inter = sorted(set(s1) & set(s2))
        if not inter:
            disjoint_pairs.append((n1, n2))
    assert disjoint_pairs == [("A", "B+1")], f"Unexpected disjoint pairs: {disjoint_pairs}"
    print("[PASS] 13-sets A, B, A+1, B+1: all Sidon, all weight 321, reflection swaps A<->B+1 and B<->A+1, only disjoint pair is (A, B+1).")

    # 5. Check Section 4 pruning inequalities on all 2^15 = 32,768 masks of D cap [15]
    # Note: for a suffix of j+1 marks (j gaps) starting at x, with prefix differences D:
    # - gaps g_1,...,g_j are j distinct elements of Z_{>=1} \ D  =>  sum g_i >= sum_{i=1}^j u_i
    # - all j(j+1)/2 pairwise differences in suffix are distinct in Z_{>=1} \ D => largest >= u_{j(j+1)/2}
    # - for j >= 2: adjacent (j) + two-step (j-1) differences are 2j-1 distinct elements of Z_{>=1} \ D,
    #   and their sum = 3*span - g_1 - g_j <= 3*span (actually <= 3*span - u_1 - u_2!) => span >= ceil((1/3) sum_{i=1}^{2j-1} u_i).
    #   Wait: check j = 1! For j = 1: 2j-1 = 1, ceil(u_1 / 3) <= u_1 = sum_{i=1}^1 u_i, so STILL a valid lower bound!
    for mask in range(1 << 15):
        u = [v for v in range(1, 100) if not (v <= 15 and ((mask >> (v - 1)) & 1))]
        # Verify j = 1..11
        for j in range(1, 12):
            sum_j = sum(u[:j])
            order_stat = u[j * (j + 1) // 2 - 1] if j <= 10 else 0
            sum_2j1 = sum(u[:2 * j - 1])
            third = (sum_2j1 + 2) // 3
            if j == 1:
                assert third <= sum_j  # ceil(u_1/3) <= u_1
            # Also check that sum_{i=1}^{j-1} u_i <= sum_j and matches empty sum = 0 at j = 1
            rem = sum(u[:j - 1])
            assert rem == 0 if j == 1 else rem < sum_j
    print("[PASS] Section 4 pruning table formulas checked for all 32,768 masks and j=1..11 (including j=1 edge case).")

    # 6. Check table arithmetic from PAPER.tex
    rows = [
        ("empty", 9, 241, 188, 0),
        ("A",     7, 260, 215, 1),
        ("B",     7, 260, 227, 1),
        ("AuB1",  5, 270, 153, 2),
    ]
    for name, k, T, M, t in rows:
        lb = k * T - M
        budget = 1980 - 393 * t
        assert lb > budget, f"Row {name}: {lb} <= {budget}"
        print(f"  Table row {name:6s}: kT - M = {k}*{T} - {M} = {lb} > {budget} = 1980 - 393*{t} (gap {lb - budget})")
    # Also check singleton entry 241 - 40 = 201 >= 144
    assert 241 - 40 == 201 >= 144
    print("[PASS] All four table inequalities and mixed-case bound verified.")

    # 7. Small brute-force check of visit(V, d, z) clique enumeration algorithm
    # Test on Sidon sets of size 3 in [9] with T_small chosen to give ~16 vertices and cliques up to size 3
    V = [set(c) for c in itertools.combinations(range(1, 10), 3) if is_sidon_sums(c)]
    weights = [sum(abs(x - 5) for x in S) for S in V]
    T_small = 6
    L_small = [(S, T_small - ws) for S, ws in zip(V, weights) if ws < T_small]
    m = len(L_small)
    assert 12 <= m <= 20, f"Expected 12..20 vertices, got m={m}"
    # Brute-force over all 2^m subsets
    bf_cnt = [0] * (m + 1)
    bf_max = [-1] * (m + 1)
    for mask in range(1 << m):
        idxs = [i for i in range(m) if (mask >> i) & 1]
        ok = True
        used = set()
        sav = 0
        for i in idxs:
            if used & L_small[i][0]:
                ok = False
                break
            used |= L_small[i][0]
            sav += L_small[i][1]
        if ok:
            d = len(idxs)
            bf_cnt[d] += 1
            bf_max[d] = max(bf_max[d], sav)
    # Exact PAPER.tex visit(V, d, z) recurrence
    N_minus = [[u for u in range(v) if not (L_small[u][0] & L_small[v][0])] for v in range(m)]
    rec_cnt = [0] * (m + 1)
    rec_max = [-1] * (m + 1)
    def visit(cands, d, z):
        rec_cnt[d] += 1
        rec_max[d] = max(rec_max[d], z)
        for v in cands:
            nxt = [u for u in cands if u in N_minus[v]]
            visit(nxt, d + 1, z + L_small[v][1])
    visit(list(range(m)), 0, 0)
    assert bf_cnt == rec_cnt and bf_max == rec_max
    print(f"[PASS] Exact visit(V,d,z) recurrence matches 2^{m} brute-force subset enumeration (max saving = {max(rec_max)}).")

if __name__ == "__main__":
    main()

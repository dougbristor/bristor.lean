#!/usr/bin/env python3
# SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
"""brute_rest.py: AnySigns.lean and NormMin.lean checked without Lean. ~10 s, four processes.
Signs: for a sign matrix s and a support S, the closed directions are the null space of (N c = L 1 on S), found by exact elimination
over Q; prediction: always one line, no zero coefficient on S; and the direction, put through the product itself, does close.
All matrices at n = 2, 3; n = 4 all 4096; random at n = 5 to 7. Theorem C: near-minimisers, the bounds of both halves."""
import itertools, random, sys, math
from fractions import Fraction as F
from multiprocessing import Pool
def null(M, cols):                                   # exact null space
    M = [[F(v) for v in r] for r in M]; piv = []; r = 0
    for c in range(cols):
        k = next((i for i in range(r, len(M)) if M[i][c]), None)
        if k is None: continue
        M[r], M[k] = M[k], M[r]; q = M[r][c]; M[r] = [v/q for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]: f = M[i][c]; M[i] = [a-f*b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    out = []
    for f in (c for c in range(cols) if c not in piv):
        v = [F(0)]*cols; v[f] = F(1)
        for i, p in enumerate(piv): v[p] = -M[i][f]
        out.append(v)
    return out
def closes(s, x):                                    # x^2 = p + q x, from the rule e_a e_b = s_ab e_b
    n = len(x); y = [sum(s[a][m]*x[a]*x[m] for a in range(n) if a != m) for m in range(n)]
    q = next(y[m]/x[m] for m in range(n) if x[m])
    return all(y[m] == q*x[m] for m in range(n))
def signs(job):
    n, mats, diag = job; bad = cases = 0
    for bits in mats:
        it = iter(bits); s = [[0 if a == b else next(it) for b in range(n)] for a in range(n)]
        for k in range(1, n+1):
            for S in itertools.combinations(range(n), k):
                N = null([[diag if a == m else s[a][m] for a in S] + [-1] for m in S], k+1); cases += 1
                ok = len(N) == 1 and all(N[0][:k])
                if ok and not diag:
                    x = [F(0)]*n
                    for a, v in zip(S, N[0]): x[a] = v
                    ok = closes(s, x)
                bad += not ok
    return cases, bad
def value(n):
    a = (n-2)//2; s = 7/16/a; g = [math.sqrt(.5-i*s) for i in range(a+1)]
    z = g + [-g[a]] + g[::-1]; c = [z[i+1]-z[i] for i in range(len(z)-1)] + [0.]*(n % 2); r = z[0]
    T = sum(c); h = 0; Q = 0                         # from the rule: slot m of x^2 = c_m (2r + before - after)
    for v in c: Q += (v*(2*r + h - (T-h-v)))**2; h += v
    P = sum(v*v for v in c); return n*((r*r-P)**2+Q)/(r*r+P)**2, 49/64 + 30*s
if __name__ == "__main__":
    R = random.Random(1); pm = (1, -1)
    allm = lambda n: list(itertools.product(pm, repeat=n*(n-1))); rnd = lambda n, k: [[R.choice(pm) for _ in range(n*(n-1))] for _ in range(k)]
    m4 = allm(4); jobs = [(2, allm(2), 0), (3, allm(3), 0)] + [(4, m4[i::4], 0) for i in range(4)] + [(5, rnd(5, 150), 0), (6, rnd(6, 60), 0), (7, rnd(7, 20), 0)]
    with Pool(4) as P: out = P.map(signs, jobs, 1)
    fail = 0
    for n in range(2, 8):
        c = sum(o[0] for j, o in zip(jobs, out) if j[0] == n); b = sum(o[1] for j, o in zip(jobs, out) if j[0] == n); fail += b > 0
        print(f"{'FAIL' if b else 'ok  '} signs n={n}: {c} (sign matrix, support) cases, each one line with no zero: {c-b}")
    c, b = signs((3, allm(3), 1)); fail += b == 0    # plant: diagonal 1 in place of 0 breaks the parity argument
    print(f"{'ok  ' if b else 'FAIL'} plant (diagonal 1): {b} of {c} cases break")
    for n in (64, 65, 400, 401, 4000, 100001):
        v, up = value(n); low = (7/8-2/math.sqrt(n))**2; ok = low <= v <= up; fail += not ok
        print(f"{'ok  ' if ok else 'FAIL'} C n={n}: {low:.4f} <= {v:.4f} <= {up:.4f}   (49/64 = {49/64:.4f})")
    sys.exit(bool(fail))

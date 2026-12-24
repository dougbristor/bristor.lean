#!/usr/bin/env python3
# SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
"""brute_mirror.py: NoMirror.lean checked without Lean or its argument. One process, run by hand.
Product from the table e_a^2 = -1, e_a e_b = s_ab e_b over F_p. A linear map with L(1) = 1 is a choice of images f_1 .. f_n. Search all of
them, pair by pair, for f_b f_a = s_ab f_b (reverses products) and, as the control, f_a f_b = s_ab f_b (keeps them: x -> x must turn up).
Prediction: a reversing map exists exactly when s = 0."""
import itertools, random, sys
def mul(x, y, s, p):
    n = len(x)-1; z = [x[0]*v for v in y]
    for a in range(1, n+1):
        z[a] += x[a]*y[0]; z[0] -= x[a]*y[a]
        for b in range(1, n+1):
            if a != b: z[b] += s[a-1][b-1]*x[a]*y[b]
    return tuple(v % p for v in z)
def rank(M, p):
    M = [list(r) for r in M]; r = 0
    for c in range(len(M[0])):
        k = next((i for i in range(r, len(M)) if M[i][c]), None)
        if k is None: continue
        M[r], M[k] = M[k], M[r]; q = pow(M[r][c], -1, p); M[r] = [v*q % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]: f = M[i][c]; M[i] = [(a-f*b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r
def find(n, s, p, flip):
    one = (1,)+(0,)*n; root = [f for f in itertools.product(range(p), repeat=n+1) if mul(f, f, s, p) == (p-1,)+(0,)*n]
    def ok(fs, g):
        b = len(fs)
        for a, f in enumerate(fs):               # e_a e_b = s_ab e_b and e_b e_a = s_ba e_a
            l, r = (mul(g, f, s, p), mul(f, g, s, p)) if flip else (mul(f, g, s, p), mul(g, f, s, p))
            if l != tuple(s[a][b]*v % p for v in g) or r != tuple(s[b][a]*v % p for v in f): return False
        return rank([one, *fs, g], p) == b+2
    def go(fs): return len(fs) == n or any(go(fs+[g]) for g in root if ok(fs, g))
    return go([])
def mat(n, v): it = iter(v); return [[0 if a == b else next(it) for b in range(n)] for a in range(n)]
if __name__ == "__main__":
    R = random.Random(1); fail = 0
    jobs = [(2, p, itertools.product(range(p), repeat=2), "all numbers") for p in (3, 5, 7)] + [(3, 3, itertools.product(range(3), repeat=6), "all numbers")]
    jobs += [(n, 3, [[R.choice((1, 2)) for _ in range(n*(n-1))] for _ in range(k)] + [[0]*(n*(n-1))], "random signs, and s = 0") for n, k in ((4, 40), (5, 3))]
    for n, p, vs, what in jobs:
        c = bad = got = 0
        for v in vs:
            s = mat(n, v); m = find(n, s, p, True); c += 1; got += m; bad += m != (not any(v)) or not find(n, s, p, False)
        fail += bad > 0 or got != 1; print(f"{'FAIL' if bad or got != 1 else 'ok  '} n={n} F{p}, {what}: {c} rules, {got} with a mirror (s = 0); the control map found in all", flush=True)
    sys.exit(bool(fail))

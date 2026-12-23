#!/usr/bin/env python3
# SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
"""brute_sq.py: count the invertible linear L with L(x^2) = L(x)^2 over F_p by complete search. No Lean, no point form.
Prediction from the Lean proof: p >= 5 gives exactly {1, sigma} (2 maps); p = 3 gives the dihedral group, 2(n+1) maps.
Product built from the rule alone: e_a e_a = -1, e_a e_b = t sgn(b-a) e_b. L(1) is searched too, not assumed to be 1.
With the dial t (RingSym.lean): t^2 = 4 gives 2(n+1) maps, any other t != 0 gives 2; and of those maps exactly 2 keep the
full product and none reverses it, at every t != 0. F_3 is t^2 = 1 = 4."""
import itertools, sys
def run(n, p, flip=False, t=1, full=False):
    N = n + 1
    def mul(x, y):
        z = [0]*N
        for a in range(N):
            for b in range(N):
                c = x[a]*y[b]
                if a == 0: z[b] += c
                elif b == 0: z[a] += c
                elif a == b: z[0] -= c
                else: z[b] += t*c if (a < b) != (flip and (a, b) == (1, 2)) else -t*c
        return tuple(v % p for v in z)
    add = lambda x, y: tuple((a+b) % p for a, b in zip(x, y))
    lin = lambda im, x: tuple(sum(x[q]*im[q][s] for q in range(N)) % p for s in range(N))
    V = list(itertools.product(range(p), repeat=N)); zero = (0,)*N
    E = [tuple(int(i == q) for i in range(N)) for q in range(N)]
    sq = {v: mul(v, v) for v in V}
    def sym(x, y): return add(mul(x, y), mul(y, x))
    def rank(M):
        M = [list(r) for r in M]; r = 0
        for c in range(N):
            k = next((i for i in range(r, N) if M[i][c]), None)
            if k is None: continue
            M[r], M[k] = M[k], M[r]; inv = pow(M[r][c], -1, p); M[r] = [v*inv % p for v in M[r]]
            for i in range(N):
                if i != r and M[i][c]: f = M[i][c]; M[i] = [(a-f*b) % p for a, b in zip(M[i], M[r])]
            r += 1
        return r
    found = []
    # L keeps squares  <=>  (p odd) it keeps e_a^2 and e_a e_b + e_b e_a on the basis. Grow L one image at a time.
    neg = lambda v: tuple(-a % p for a in v)
    for u in (v for v in V if v != zero and sq[v] == v):
        half = [v for v in V if sq[v] == neg(u) and sym(u, v) == add(v, v)]
        def grow(im):
            q = len(im)
            if q == N:
                if rank(im) == N: found.append(tuple(im))
                return
            for v in half:
                ok = True
                cand = im + [v]
                for a in range(1, q):
                    s = sym(E[a], E[q])              # involves only e_a, e_q
                    if tuple(sum(s[k]*cand[k][i] for k in range(q+1)) % p for i in range(N)) != sym(im[a], v): ok = False; break
                if ok: grow(cand)
        grow([u])
    for im in found:                                 # the definition itself, on every vector
        assert all(lin(im, sq[v]) == sq[lin(im, v)] for v in V)
    sigma = (E[0],) + tuple(neg(E[N-m]) for m in range(1, N))
    if not full: return len(found), tuple(E) in found, sigma in found
    pairs = list(itertools.product(range(N), repeat=2))
    auto = sum(all(lin(L, mul(E[a], E[b])) == mul(L[a], L[b]) for a, b in pairs) for L in found)
    anti = sum(all(lin(L, mul(E[a], E[b])) == mul(L[b], L[a]) for a, b in pairs) for L in found)
    return len(found), auto, anti
bad = 0
for n, p, want in [(2,3,6),(2,5,2),(2,7,2),(2,11,2),(3,3,8),(3,5,2),(3,7,2),(4,3,10),(4,5,2)]:
    got = run(n, p); ok = got == (want, True, True); bad += not ok
    print(f"{'ok  ' if ok else 'FAIL'} n={n} F_{p}: {got[0]} symmetries (predicted {want}), identity {got[1]}, sigma {got[2]}", flush=True)
g = run(3, 5, flip=True)                             # plant: one sign of the rule flipped (e1 e2 = -e2) at rank 3
fired = g != (2, True, True); bad += not fired
print(f"{'ok  ' if fired else 'FAIL'} plant (e1e2 sign flipped, n=3, F_5): {g} is not (2, True, True)")
for n, p in [(2,3),(2,5),(2,7),(2,11),(2,13),(3,3),(3,5),(3,7),(4,3),(4,5),(5,3)]:
    for t in range(1, p//2 + 1):                     # t and -t both, below
        want = (2*(n+1) if (t*t - 4) % p == 0 else 2, 2, 0)
        got = (run(n, p, t=t, full=True), run(n, p, t=-t, full=True)); ok = got == (want, want); bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'} n={n} F_{p} t=+-{t}: {got[0]} (keep squares, keep products, reverse products), predicted {want}", flush=True)
g = run(2, 5, t=0, full=True); fired = g != (2, 2, 0); bad += not fired   # plant: t = 0 must break the pattern
print(f"{'ok  ' if fired else 'FAIL'} plant (t = 0, n=2, F_5): {g} is not (2, 2, 0)")
sys.exit(bool(bad))

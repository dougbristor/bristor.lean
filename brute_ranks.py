#!/usr/bin/env python3
# SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
"""brute_ranks.py: the same count as brute_sq.py, at ranks 2 to 8, by numpy (not in check.sh). Run: python3 brute_ranks.py  (~seconds)
All v in F_p^(n+1) with v^2 = -1 and 1.v = v are found by testing EVERY vector; then maps e_q -> v_q are grown one unit at a time,
keeping w_a w_q + w_q w_a = t(w_q - w_a) (a < q), the polarised rule. L(1) = 1 is used here (brute_sq.py searches it, n <= 5).
No Lean, no point form. Prediction: 2(n+1) if t^2 = 4 in F_p, else 2 (t != 0)."""
import numpy as np, sys
from multiprocessing import Pool
def mul(x, y, t):                                    # rows are elements; from the rule alone
    n = x.shape[-1] - 1
    z = x[..., :1]*y + y[..., :1]*x; z[..., 0] = x[..., 0]*y[..., 0]
    for a in range(1, n+1):
        z[..., 0] -= x[..., a]*y[..., a]
        for b in range(1, n+1):
            if a != b: z[..., b] += (t if a < b else -t)*x[..., a]*y[..., b]
    return z
def run(job):
    n, p, t = job; N = n+1; roots = []
    for lo in range(0, p**N, 400000):                # every vector, in slices
        k = np.arange(lo, min(lo+400000, p**N)); V = np.stack([(k//p**i) % p for i in range(N)], 1)
        s = mul(V, V, t); s[:, 0] += 1; roots.append(V[~(s % p).any(1)])
    H = np.concatenate(roots); found = []
    def grow(im, C):                                 # C: the roots that still fit every image so far
        if len(im) == n: found.append(im); return
        for v in C:
            s = mul(v[None], C, t) + mul(C, v[None], t) - t*(C - v)
            grow(im + [v], C[~(s % p).any(1)])
    grow([], H)
    rng = np.random.default_rng(0); X = rng.integers(0, p, (300, N)); good = auto = flat = 0
    I = np.eye(N, dtype=int)
    for im in found:
        M = np.stack([I[0]] + im); L = lambda x: x @ M % p
        d = round(np.linalg.det(M.astype(float))) % p
        if d == 0: flat += 1; continue               # not onto: outside the theorem (e.g. i -> 2, j -> 3 in F_5, where 2^2 = -1)
        good += not ((L(mul(X, X, t) % p) - mul(L(X), L(X), t)) % p).any()
        auto += not ((L(mul(X, X[::-1], t) % p) - mul(L(X), L(X[::-1]), t)) % p).any()
    want = 2*N if (t*t-4) % p == 0 else 2
    return f"{'ok  ' if (good, auto) == (want, 2) and len(found) == good + flat else 'FAIL'} n={n} F_{p} t={t}: {len(H)} roots of -1 among {p**N} vectors, {good} maps keep squares (predicted {want}), {auto} keep products (predicted 2)" + (f"; {flat} not onto, left out" if flat else "")
jobs = [(n, 3, 1) for n in range(8, 1, -1)] + [(n, 5, t) for n in range(8, 1, -1) for t in (1, 2)] + [(n, 7, t) for n in (6, 5, 4, 3, 2) for t in (1, 2, 3)]
if __name__ == "__main__":
    with Pool(4) as P: out = list(P.imap_unordered(run, jobs))
    print("\n".join(sorted(out))); print(f"{sum(o.startswith('ok') for o in out)}/{len(jobs)} cases ok"); sys.exit(any(o.startswith("FAIL") for o in out))

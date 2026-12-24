#!/usr/bin/env python3
# SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
"""brute_dial.py: PlaneDial.lean checked without Lean. ~2 s, one process, run by hand.
The product is built from the rule table (e_a^2 = -1, e_a e_b = t sgn(b-a) e_b), over F_p, and every plane span{1, x} is tried.
  planes: t != 0: exactly the 2^n - 1 lines of the u_S close;  t = 0: all (p^n - 1)/(p - 1) lines close
  types:  in each closed plane, count the non-real w with w^2 = -1, 0, 1, and compare with the discriminant t^2 L^2 - 4k mod p
          (w^2 = e has non-real solutions iff e/D is a non-zero square, or D = 0 = e)"""
import itertools, sys
def square(x, t, p):                                 # x = (r, c_1 .. c_n), straight from the table
    n = len(x) - 1; y = [0]*(n+1); y[0] = x[0]*x[0]
    for a in range(1, n+1):
        y[a] += 2*x[0]*x[a]; y[0] -= x[a]*x[a]
        for b in range(1, n+1):
            if a != b: y[b] += t*(1 if b > a else -1)*x[a]*x[b]
    return [v % p for v in y]
def closes(c, t, p):                                 # c = first non-zero coefficient 1
    y = square((0,)+c, t, p); i = next(i for i, v in enumerate(c) if v); q = y[i+1]
    return all((q*v - w) % p == 0 for v, w in zip(c, y[1:]))
def uS(S, n): return tuple((-1)**sum(b < a for b in S) if a in S else 0 for a in range(n))
def run(n, p, wrong=0):
    bad = cases = 0
    lines = [(0,)*i+(1,)+r for i in range(n) for r in itertools.product(range(p), repeat=n-1-i)]
    sets = [S for k in range(1, n+1) for S in itertools.combinations(range(n), k)]
    want = {tuple(v % p for v in uS(S, n)) for S in sets}; sq = {c*c % p for c in range(1, p)}
    for t in range(p):
        got = {c for c in lines if closes(c, t, p)}; cases += 1
        bad += got != (want if t else set(lines)) or len(want) != 2**n - 1
        for S in sets:
            k = len(S); L = 1 - k % 2; D = (t*t*L - 4*k + wrong) % p; u = uS(S, n)
            for e in (-1, 0, 1):
                sols = sum(square((r,)+tuple(q*v for v in u), t, p) == [e % p]+[0]*n for r in range(p) for q in range(1, p))
                pred = (D == 0) if e == 0 else D != 0 and e*pow(D, -1, p) % p in sq
                cases += 1; bad += (sols > 0) != pred
    return cases, bad
if __name__ == "__main__":
    fail = 0
    for n, p in ((1, 7), (2, 5), (2, 11), (3, 5), (3, 7), (4, 5), (4, 7), (5, 5)):
        c, b = run(n, p); fail += b > 0; print(f"{'FAIL' if b else 'ok  '} n={n} F{p}: {c-b}/{c} cases (every t)")
    c, b = run(3, 7, wrong=1); fail += b == 0; print(f"{'ok  ' if b else 'FAIL'} plant (discriminant + 1): {b} of {c} cases break")
    sys.exit(bool(fail))

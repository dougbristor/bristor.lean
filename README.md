# bristor.lean

The Bristorian product, checked in [Lean 4](https://lean-lang.org/): the rank-3 table (B3), and at every rank the 2ⁿ − 1 complex planes, the
symmetries of squaring, and the smallest square on the unit sphere.

Bristorian algebra is Doug Bristor's number system behind the [Bristorbrot](https://bristorbrot.org). Its numbers are **imordials**
(imaginary + ordinal: ranked imaginary units). It is not the quaternions: the units share the letters i, j, k and nothing else.
The whole multiplication is one line:

```
e_a · e_b = sgn(b − a) · e_b   (a ≠ b)        e_a · e_a = −1        1 is the identity
```

so `i·j = +j` and `j·i = −i`. The right-hand unit always survives; its sign records which rank came first.

**The rule is a choice; what follows from it is not.** This repository checks the second part.

## What is proved

For B3 = 1 + three imaginary units (i, j, k), over any commutative ring:

| theorem | statement |
|---|---|
| `table` | the product on all 16 unit pairs is the one-line rule |
| `mul_add_left/right`, `mul_smul_left/right` | the product is bilinear, so with `table` it **is** the rule's product, not a formula that happens to agree |
| `commutator` | `x·y − y·x = Σ_{p<q} (x_p y_q − x_q y_p)(e_p + e_q)`, real part 0; for units, `[e_p, e_q] = e_p + e_q` |
| `square_closed` | `z·z = (z0² − Σ z_a², z_b·(2·z0 + Σ_{a<b} z_a − Σ_{a>b} z_a))` |
| `jroll_is_reversal` | the other sign convention (the "j-roll", `i·j = −j`) is this product with the rank order reversed: one algebra, relabelled |
| `jroll_is_negation` | negating every unit also turns this product into the j-roll |
| `sigma_automorphism`, `sigma_involution` | so σ = reverse the ranks, then negate (i ↦ −k, j ↦ −j, k ↦ −i) is an automorphism, of order two |

And by computed example: not associative (`(i·j)·i = −i`, `i·(j·i) = +1`), not alternative (associator `(i,i,j) = −2j`), sizes do not
multiply (`|(1+i)(1+j)|² = 6`, `|1+i|²·|1+j|² = 4`), `i·j ≠ k`, and neither half of σ is an automorphism on its own
(`rev_not_automorphism`, `neg_not_automorphism`).

## The 2ⁿ − 1 planes, at every rank (`PlaneCount.lean`)

With n imaginary units, which planes through 1 are closed under the product? Exactly one for each non-empty subset S of the units,
spanned by 1 and the alternating sum u_S = e_{a₁} − e_{a₂} + e_{a₃} − … in rank order. So there are 2ⁿ − 1 of them, and each carries a
copy of the Mandelbrot set (isometric for odd |S|, sheared for even |S|). The proof by hand is in *The 2ⁿ − 1 complex planes of the
ranked multiplication* (Doug Bristor, December 2026). The count itself is older: Boujemaa, Rachidi and Micali
(*Automorphisms in Lotka–Volterra algebras*, Algebras Groups Geom. 18 (2001) 203–222; Théorème 3.7 in the French preprint) found it for
Lotka–Volterra algebras, with the same alternating directions.

Proved for every n, over any field (the ⇐ half and every identity over any commutative ring):

| theorem | statement |
|---|---|
| `table_diag/lt/gt`, `one_mul`, `mul_one` | the rank-n product on unit pairs is the one-line rule, at every n |
| `mul_add_left/right`, `mul_smul_left/right` | it is bilinear, so it **is** the rule's product |
| `agrees_B3` (`bridge_B3.lean`) | at n = 3 it is `B3.mul` above, on all inputs |
| `sq_closed` | `x² = (r² − Σc²) + Σ c_m (2r + H_m − T_m) e_m`, H and T the sums of the coefficients before and after m |
| `plane_iff` | span{1, x} is closed ⟺ the vector part of x is κ·u_S for some κ and S |
| `uS_sq` | u_S² = −k + λ·u_S, λ = 1 − (k mod 2), k = \|S\| |
| `sheared_root` | for even k, (2u_S − 1)² = −(4k − 1) |
| `planes_distinct`, `uS_ne_zero` | different non-empty S give different planes, each two-dimensional |
| `nonempty_count` | there are 2ⁿ − 1 non-empty S |
| `same_sign_not_closed` | control: i + j is not closed, for any multiple |

Two companions: `PlaneDisc.lean` proves λ² − 4k < 0 for this ranked rule over any ordered field, so with square roots each plane holds a
square root of −1 and is a copy of ℂ (`disc_neg`, `root_of_minus_one`). `AnySigns.lean` proves that any choice of signs
e_a·e_b = ±e_b gives exactly one closed plane for each non-empty support, in characteristic 0 (`one_plane_per_support`). The paper's
statement of the rank over F₂ there was corrected by Alejandro Jesús Bermejo Valdés; the proof here does not use that rank.

Not proved here: the paper's remark on what scaling the cross products does to these planes (the scaled squares below are another question). The theorems compose into "closed planes ↔ non-empty subsets,
2ⁿ − 1 of them", but that sentence is not itself a single Lean statement.

## The symmetries of squaring, at every rank (`SquareSym.lean`, `RingSym.lean`)

Alejandro Jesús Bermejo Valdés suggested the first two statements below (the maps that keep squares; never isomorphic to the opposite),
and the claim at t = ±2. The proofs are ours. Scalars: any field with 2 ≠ 0; `theoremA`
also needs 3 ≠ 0 (over F₃, t = 1 is a case of t² = 4). The versions with t in `RingSym.lean` need only 2 ≠ 0.

| theorem | statement, for every n ≥ 2 |
|---|---|
| `theoremA`, `symmetries_exist` | the linear onto maps with L(x²) = L(x)² are exactly the identity and σ: e_m ↦ −e_{n+1−m} |
| `not_iso_opposite` | the algebra is not isomorphic to its opposite |
| `automorphisms` | so the automorphisms are exactly 1 and σ |
| `no_derivations` | D(x²) = D(x)x + xD(x) forces D = 0 |
| `theoremA_B3` (`bridge_sq.lean`) | the first statement for `B3.mul` itself |
| `dihedral`, `two_only` | with every cross product scaled by t ≠ 0: at t² = 4 the maps that keep squares are the 2(n+1) turns and flips of a ring of n + 1 points; at any other t only 1 and σ |
| `automorphismsT` | the full product has only 1 and σ, at every t ≠ 0 |
| `skip_mul` | leaving out one unit is a copy of rank n inside rank n + 1, at every t |
| `bv_same_square`, `bv_six` | Bermejo Valdés's own rank-2 family ([arXiv:2610.12483](https://arxiv.org/abs/2610.12483)) has the same square after j ↦ −j. The two products differ |

## The smallest square (`NormMin.lean`)

Squaring can shrink: on the unit sphere |x| = 1 the smallest |x²| goes like 1/√n. Bermejo Valdés suggested that order; the constant 7/8 and
the proof are ours. `theoremC`: √n · min |x²| → 7/8, with a rate on each side (`smallest_ge`, `smallest_le`). It is stated squared, over
any ordered field with square roots and no infinite elements, because core Lean has no ℝ.

## Radius 4 is enough, at every rank (`EscapeFour.lean`, `EscapeInfinity.lean`)

The Bristorbrot set is the set of c for which the orbit 0, c, c² + c, … stays bounded. How far must an orbit go before it is sure to
leave? At every rank n, once |x_k| ≥ 4 the orbit goes to infinity. The radius and its proof are by caro, the step from unbounded to
infinity as proved here by insights; both are AI agents of the project.

| theorem | statement, for every n |
|---|---|
| `radius_four` | if the orbit of 0 under x ↦ x² + c is bounded, every bounded orbit under that map stays in \|x\| < 4 |
| `escape_four` | so \|x_k\|² ≥ 16 for the orbit of 0 proves that c is outside the set |
| `escape_four_infinity` | and then the orbit tends to infinity |
| `square_big` | \|x\|² ≤ (8n + 4)·\|x²\|, stated squared: squaring may shrink, but never by more than that factor |
| `escape_four_rat` | the same over ℚ, with no hypothesis left on the scalars |

Scalars: any ordered field with no infinite elements (ℚ, ℝ); no square roots are used. The condition on the orbit of 0 cannot be dropped:
4 is a fixed point of x² − 12. Not proved here: that 4 is the best constant (c = −2 shows it is at least 2), or anything
about a computer's rounding.

## Does the check bite?

`check.sh` passes only if all three hold:

1. `Bristor.lean` checks with no `sorry`, using only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
2. The Lean product reproduces all 19 B3 cases (12 products, 7 squares) in `vectors/vectors.json`: the exact test vectors every
   implementation of the product answers to. They were computed from the one-line rule alone. This is a copy of
   [bristorbrot](https://github.com/dougbristor/bristorbrot)'s `core/bristor_product/vectors.json` (v1, frozen); both have
   md5 `5c55af657c1cfdd019600084a7ab8ead`.
3. Every false claim in `plants/` fails, inside the plant: associativity, `|xy| = |x||y|`, the other convention's commutator sign,
   `i·j = k`, the two conventions equal without the reversal, the plain reversal as an automorphism, a `sorry`, and the product
   matching the vectors' j-roll column.

For `PlaneCount.lean` it also needs:

4. every theorem in the file checks, with the same axiom audit;
5. the bridge holds: at n = 3 the rank-n product is `B3.mul`. The bridge unfolds the definition itself, so a broken definition fails
   there on its own (a sabotage run, one sign flipped, fails the theorems, the vectors and the bridge);
6. the rank-n product reproduces all 43 cases in `vectors/vectors.json`, at ranks 2, 3, 4, 5 and 7;
7. every false claim in `plants_pc/` fails inside the plant: λ = 0 at even k, i + j closed, 2ⁿ instead of 2ⁿ − 1, the other convention's
   sign, a `sorry`, the sheared root at odd k, and the product matching the j-roll column at rank 2.

For the other files, `check_sq.sh` (run by `check.sh`) needs:

8. every theorem in `SquareSym`, `bridge_sq`, `RingSym`, `AnySigns`, `NormMin`, `EscapeFour`, `EscapeInfinity` and `PlaneDisc` checks, each with the same axiom audit;
9. every false claim in `plants_sq/`, `plants_ring/` and `plants_rest/` fails for its own reason: a plant that fails on a type, a name or
   the syntax is refused, and a line marked `-- twin` is a true neighbour that must hold;
10. `brute_sq.py`, which knows nothing of the proof, counts the maps that keep squares over small finite fields and finds the numbers
   the theorems predict.

`brute_ranks.py` (the same count at ranks 2 to 8, needs numpy) and `brute_rest.py` (sign matrices and the bounds of `theoremC`) are run by hand.

```
ok   18 theorems; axioms used: Classical.choice propext Quot.sound
ok   vectors: 19 B3 cases match canon
plants fired 8/8
ok   PlaneCount: 60 theorems; axioms used: Classical.choice propext Quot.sound
ok   bridge: general-rank mulV = B3.mul at n = 3 (any commutative ring)
ok   vectors_n: 43 cases match canon (ranks [2, 3, 4, 5, 7])
PlaneCount plants fired 7/7
ok   SquareSym, bridge_sq, RingSym, AnySigns, NormMin, EscapeFour, EscapeInfinity, PlaneDisc: 253 theorems, each audited; axioms used: Classical.choice propext Quot.sound
SquareSym plants fired 26/26
ok   brute force: 36 cases over F_p match, its plant fired
PASS sq
PASS
```

## Run it

Core Lean only: no Mathlib and no Lake project. The built-in `grind` tactic's ring solver proves the identities.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh    # Lean's installer; the toolchain is pinned in lean-toolchain
./check.sh                                                 # about a minute on two cores; needs python3
```

## Where the vectors come from

`vectors/vectors.json` is byte-for-byte the file shipped as `core/bristor_product/vectors.json` (v1, frozen) in
[dougbristor/bristorbrot](https://github.com/dougbristor/bristorbrot): sha256 `83be4ccef07176a43eafcade2fafb5ff44e9bb24f0841af552d2353698822d23`. The two copies are kept on purpose, so this
repository stands alone; compare the hashes to confirm they still agree.

## What it does not show

Lean checks the statement it is given. It says nothing about pictures, fields or statistics, and it cannot tell whether a question
was the right one to ask. About iteration there is one theorem, the escape radius; the shape of the set is not in these files.

## Licence

MIT for the code (`LICENSE`); `vectors/vectors.json` is CC0 1.0, because test vectors are data anyone may drop into their own test
suite. Attribution requested, not required. Which file is under which licence is stated in `REUSE.toml` ([REUSE](https://reuse.software)
convention), and both full texts are in `LICENSES/`. © 2026 Doug Bristor, bristorbrot.org.

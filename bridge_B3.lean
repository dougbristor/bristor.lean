-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean
/-! Bridge (check.sh prepends Bristor.lean and PlaneCount.lean): at n = 3 the rank-recursive
product of PlaneCount.lean is Bristor.lean's audited `B3.mul`, on all inputs over any commutative ring.
Unfolds `BN.mulV` itself (not the `mulV_cons` lemma), so a broken definition fails HERE on its own. -/
theorem BN.agrees_B3 {α : Type} [Lean.Grind.CommRing α] (x y : B3 α) :
    BN.mulV x.r y.r [x.i, x.j, x.k] [y.i, y.j, y.k] =
      ((B3.mul x y).r, [(B3.mul x y).i, (B3.mul x y).j, (B3.mul x y).k]) := by
  cases x; cases y
  simp only [BN.mulV, BN.sumL_cons, BN.sumL_nil, BN.smulL_cons, BN.smulL_nil, BN.addL_cons,
    BN.addL_nil_left, B3.mul, Prod.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

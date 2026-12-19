-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the plain rank reversal is an automorphism (it is not: it turns the i-roll into the j-roll; only reversal + negation, σ, is)
theorem plant_rev_aut {α : Type} [Lean.Grind.CommRing α] (x y : B3 α) :
    B3.mul (B3.rev x) (B3.rev y) = B3.rev (B3.mul x y) := by
  cases x; cases y; simp only [B3.mul, B3.rev, B3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

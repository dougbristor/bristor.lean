-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the identity is the ONLY symmetry (false: σ is one too, `symmetries_exist`, `sigma_ne_id`).
theorem plant_id_only {α : Type} [Lean.Grind.Field α] {n : Nat} (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) (h3 : (3 : α) ≠ 0)
    {L : AN.A α n → AN.A α n} (H : AN.SquareSym L) : ∀ x, L x = x := by
  rcases AN.theoremA hn h2 h3 H with h | h
  · exact h
  · intro x; rw [h]; apply AN.A.ext' <;> simp only [AN.sigma] <;> grind

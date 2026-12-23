-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on Theorem A's shape (Lean only warns; the check must refuse it).
theorem plant_sq_sorry {α : Type} [Lean.Grind.Field α] {n : Nat} {L : AN.A α n → AN.A α n} (H : AN.SquareSym L) :
    (∀ x, L x = x) ∨ (∀ x, L x = AN.sigma x) := by sorry

-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the dihedral theorem's shape (Lean only warns; the check must refuse it).
theorem plant_ring_sorry {α : Type} [Lean.Grind.Field α] {n : Nat} {t : α} (L : AN.A α n → AN.A α n) :
    AN.SquareSymT t L ↔ ∃ f k, ∀ x, L x = AN.ringMap t f k x := by sorry

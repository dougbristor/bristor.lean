-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_e_sorry {n : Nat} (c : AN.A Rat n) (h : ∃ B, ∀ k, AN.N2 (AN.orbit c AN.zero k) ≤ B) (k : Nat) : AN.N2 (AN.orbit c AN.zero k) < 16 := by sorry

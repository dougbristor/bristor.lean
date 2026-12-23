-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_f_sorry {n : Nat} (c : AN.A Rat n) (k : Nat) (h : 16 ≤ AN.N2 (AN.orbit c AN.zero k)) (B : Rat) :
    ∃ k0, ∀ k, k0 ≤ k → B < AN.N2 (AN.orbit c AN.zero k) := by sorry

-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_i_sorry {n : Nat} (t : Rat) (ht : t ≠ 0) (x : AN.A Rat n) :
    AN.closedT t x ↔ ∃ (κ : Rat) (S : Fin n → Bool), x = AN.pl x.r κ (AN.uE S) := by sorry

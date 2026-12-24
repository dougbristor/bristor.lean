-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_k_sorry {n : Nat} (t : Rat) (ht : t ≠ 0) :
    ∃ P : List (AN.A Rat n → Prop), P.length = 2 ^ n - 1 ∧ P.Nodup ∧ ∀ V, V ∈ P ↔ AN.ClosedPlane t V := by sorry

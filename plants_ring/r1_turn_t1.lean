-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the turn keeps squares at t = 1 (false: only at t² = 4, `turn_iff`).
theorem plant_turn_t1 {α : Type} [Lean.Grind.Field α] {n : Nat} (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) :
    AN.SquareSymT (1 : α) (AN.ringMap 1 false 1 : AN.A α n → AN.A α n) := by
  exact AN.ringMap_keeps h2 (by grind) false 1

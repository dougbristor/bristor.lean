-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the closed copy keeps squares at t = 1 (false: `close_sq_iff`).
theorem plant_closed {α : Type} [Lean.Grind.Field α] {n : Nat} (hn : 1 ≤ n) (h2 : (2 : α) ≠ 0) (h1 : (1 : α) ≠ 0) (x : AN.A α n) :
    AN.close 1 (AN.mulT 1 x x) = AN.mulT 1 (AN.close 1 x) (AN.close 1 x) :=
  (AN.close_sq_iff hn h2 h1).2 (by grind) x

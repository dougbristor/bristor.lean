-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the lower bound's shape.
theorem plant_c_sorry {n : Nat} (x : AN.A Rat n) (hx : AN.N2 x = 1) : (49 / 64 : Rat) ≤ AN.nt n * AN.N2 (AN.mul x x) := by sorry

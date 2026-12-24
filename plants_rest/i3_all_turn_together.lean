-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): every even plane is dual at the same t (false: at t = 4 the plane with k = 4 is dual, the pair's is split).
example : AN.discT (4 : Rat) (fun _ : Fin 4 => true) = 0 := by decide +kernel -- twin
example : 0 < AN.discT (4 : Rat) (fun i : Fin 4 => decide (i.val < 2)) := by decide +kernel -- twin
example : ¬ (AN.discT (4 : Rat) (fun i : Fin 4 => decide (i.val < 2)) = 0) := by decide +kernel -- twin
example : AN.discT (4 : Rat) (fun i : Fin 4 => decide (i.val < 2)) = 0 := by decide +kernel

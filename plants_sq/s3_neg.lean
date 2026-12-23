-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): negating every unit keeps squares at rank 2 (false on i + 2j).
example : (AN.mul (⟨0, fun m => if m = 0 then -1 else -2⟩ : AN.A Int 2) ⟨0, fun m => if m = 0 then -1 else -2⟩).v 0
    = -(AN.mul (⟨0, fun m => if m = 0 then 1 else 2⟩ : AN.A Int 2) ⟨0, fun m => if m = 0 then 1 else 2⟩).v 0 := by decide

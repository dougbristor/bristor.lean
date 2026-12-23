-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the plain swap i ↔ j keeps squares at rank 2 (false: (2i+j)² has i-part −2, (i+2j)² has j-part +2).
example : (AN.mul (⟨0, fun m => if m = 0 then 2 else 1⟩ : AN.A Int 2) ⟨0, fun m => if m = 0 then 2 else 1⟩).v 0
    = (AN.mul (⟨0, fun m => if m = 0 then 1 else 2⟩ : AN.A Int 2) ⟨0, fun m => if m = 0 then 1 else 2⟩).v 1 := by decide

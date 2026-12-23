-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): his rank-2 product and ours are the same map after j ↦ −j (false: only the squares are). Tested on i·j at t = 1.
example : let i : AN.A Int 2 := ⟨0, fun m => if m = 0 then 1 else 0⟩
    let j : AN.A Int 2 := ⟨0, fun m => if m = 0 then 0 else 1⟩
    (AN.mulBV 1 i ⟨0, fun m => if m = 0 then 0 else -1⟩).v 1 = -(AN.mulT 1 i j).v 1 := by decide

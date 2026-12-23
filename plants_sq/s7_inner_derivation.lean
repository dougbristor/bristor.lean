-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): x ↦ e₁x − xe₁ is a derivation, the associative habit (false here: tested on e₁e₂, rank 2, all three parts).
example :
    let i : AN.A Int 2 := ⟨0, fun m => if m = 0 then 1 else 0⟩
    let j : AN.A Int 2 := ⟨0, fun m => if m = 0 then 0 else 1⟩
    let c : AN.A Int 2 → AN.A Int 2 := fun x => AN.add (AN.mul i x) (AN.smul (-1) (AN.mul x i))
    let l := c (AN.mul i j)
    let r := AN.add (AN.mul (c i) j) (AN.mul i (c j))
    l.r = r.r ∧ l.v 0 = r.v 0 ∧ l.v 1 = r.v 1 := by decide

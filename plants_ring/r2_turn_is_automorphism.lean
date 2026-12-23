-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): at t = 2 the threefold turn keeps the full product too (false: Aut = {1, σ}). Rank 2, over ℤ, on the turn's
-- own matrix (`turn_rank2`), tested on ij = 2j.
example : let T : AN.A Int 2 → AN.A Int 2 := fun x => ⟨x.r - x.v 1, fun m => if m = 0 then x.v 1 else -(x.v 0 + x.v 1)⟩
    let i : AN.A Int 2 := ⟨0, fun m => if m = 0 then 1 else 0⟩
    let j : AN.A Int 2 := ⟨0, fun m => if m = 0 then 0 else 1⟩
    (T (AN.mulT 2 i j)).v 0 = (AN.mulT 2 (T i) (T j)).v 0 ∧ (T (AN.mulT 2 i j)).v 1 = (AN.mulT 2 (T i) (T j)).v 1 := by decide

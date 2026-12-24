-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): with four units K at t = 1 the other units may meet in any way (false: with + both ways the map loses the square). True twin first: antisymmetric between them, it keeps squares.
noncomputable def t1K : Fin 6 → Bool := fun a => decide (a.val < 4)
noncomputable def t1a : Fin 6 → Fin 6 → Rat := fun a b => if a.val = 5 ∧ b.val = 4 then -1 else 1
example : AN.SqMap (fun a b => t1a a b * 1) (fun a b => AN.turned t1a t1K a b * 1) (AN.shapeL 1 t1a t1K) := AN.shape_many_back (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) -- twin
noncomputable def t1x : AN.A Rat 6 := ⟨0, fun a => if a.val < 4 then 0 else 1⟩
example : (AN.shapeL 1 (fun _ _ => 1) t1K (AN.mulC (fun _ _ => 1) t1x t1x)).r = 2 ∧ (AN.mulC (fun _ _ => (1 : Rat)) (AN.shapeL 1 (fun _ _ => 1) t1K t1x) (AN.shapeL 1 (fun _ _ => 1) t1K t1x)).r = -2 := by decide +kernel -- twin
example : (AN.shapeL 1 (fun _ _ => 1) t1K (AN.mulC (fun _ _ => 1) t1x t1x)).r = (AN.mulC (fun _ _ => (1 : Rat)) (AN.shapeL 1 (fun _ _ => 1) t1K t1x) (AN.shapeL 1 (fun _ _ => 1) t1K t1x)).r := by decide +kernel

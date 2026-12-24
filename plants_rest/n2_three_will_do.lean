-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): three units with every sign + will do in place of four (false: at rank 4, e₄ ↦ 2 − (e₁ + e₂ + e₃) − e₄ has square 0). True twins first: with four units
-- the theorem applies (so its hypotheses can hold), and it gives back the four.
theorem n2_swap_is_a_map : AN.SqMap (fun _ _ : Fin 5 => (1 : Rat)) (fun _ _ => 1) AN.swap6 where -- twin
  add x y := AN.A.ext' (by simp only [AN.swap6, AN.add]; grind) (fun m => by simp only [AN.swap6, AN.add]; split <;> grind)
  smul c x := AN.A.ext' (by simp only [AN.swap6, AN.smul]; grind) (fun m => by simp only [AN.swap6, AN.smul]; split <;> grind)
  onto y := ⟨AN.swap6 y, AN.swap_swap y⟩
  sq := AN.swap_squares
theorem n2_four : AN.fsum (fun a : Fin 5 => AN.ind (AN.swap6 (AN.eU a : AN.A Rat 5)).r) = 4 := -- twin
  (AN.two_zeros (fun _ _ _ => by decide +kernel) (fun _ _ _ => by decide +kernel) n2_swap_is_a_map (a₁ := 0) (a₂ := 1) (b₀ := 4) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
noncomputable def n2L (x : AN.A Rat 4) : AN.A Rat 4 := ⟨x.r + 2 * x.v 3, fun m => if m.val = 3 then -(x.v 3) else x.v m - x.v 3⟩
example : ¬ ((n2L (AN.mulC (fun _ _ => 1) (AN.eU 3) (AN.eU 3))).r = (AN.mulC (fun _ _ => (1 : Rat)) (n2L (AN.eU 3)) (n2L (AN.eU 3))).r) := by decide +kernel -- twin
example : (n2L (AN.mulC (fun _ _ => 1) (AN.eU 3) (AN.eU 3))).r = (AN.mulC (fun _ _ => (1 : Rat)) (n2L (AN.eU 3)) (n2L (AN.eU 3))).r := by decide +kernel

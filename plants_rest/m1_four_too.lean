-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): squares give products at τ = 4 too (false: at rank 2 with e₁e₂ = 2e₂, e₁ ↦ e₁, e₂ ↦ −1 + e₁ − e₂ keeps squares only). True twins first.
noncomputable def m1s : Fin 2 → Fin 2 → Rat := fun a b => if a.val < b.val then 2 else -2
noncomputable def m1L (x : AN.A Rat 2) : AN.A Rat 2 := ⟨x.r - x.v 1, fun m => if m.val = 0 then x.v 0 + x.v 1 else -(x.v 1)⟩
noncomputable def m1e (x y : AN.A Rat 2) : Prop := x.r = y.r ∧ x.v 0 = y.v 0 ∧ x.v 1 = y.v 1
noncomputable instance (x y : AN.A Rat 2) : Decidable (m1e x y) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
noncomputable def m1x : AN.A Rat 2 := ⟨3, fun m => if m.val = 0 then 5 else 7⟩
example : m1e (m1L (AN.mulC m1s (AN.eU 0) (AN.eU 0))) (AN.mulC m1s (m1L (AN.eU 0)) (m1L (AN.eU 0))) := by decide +kernel -- twin
example : m1e (m1L (AN.mulC m1s (AN.eU 1) (AN.eU 1))) (AN.mulC m1s (m1L (AN.eU 1)) (m1L (AN.eU 1))) := by decide +kernel -- twin
example : m1e (m1L (AN.mulC m1s m1x m1x)) (AN.mulC m1s (m1L m1x) (m1L m1x)) := by decide +kernel -- twin
example : ¬ m1e (m1L (AN.mulC m1s (AN.eU 0) (AN.eU 1))) (AN.mulC m1s (m1L (AN.eU 0)) (m1L (AN.eU 1))) := by decide +kernel -- twin
example : m1e (m1L (AN.mulC m1s (AN.eU 0) (AN.eU 1))) (AN.mulC m1s (m1L (AN.eU 0)) (m1L (AN.eU 1))) := by decide +kernel

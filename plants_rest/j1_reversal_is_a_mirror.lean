-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): reversing the ranks without the minus signs, e₁ ↔ e₂, reverses products of the ranked rule (false: e₁e₂ = e₂ goes to e₁, and e₁·e₂ is e₂).
noncomputable def j1swap (x : AN.A Rat 2) : AN.A Rat 2 := ⟨x.r, fun m => x.v m.rev⟩
noncomputable def j1s : Fin 2 → Fin 2 → Rat := fun a b => if a.val < b.val then 1 else -1
example : (j1swap (AN.mulC j1s (AN.eU 0) (AN.eU 1))).v 0 = 1 ∧ (AN.mulC j1s (j1swap (AN.eU 1)) (j1swap (AN.eU 0))).v 0 = 0 := by decide +kernel -- twin
example : ¬ ((j1swap (AN.mulC j1s (AN.eU 0) (AN.eU 1))).v 0 = (AN.mulC j1s (j1swap (AN.eU 1)) (j1swap (AN.eU 0))).v 0) := by decide +kernel -- twin
example : (j1swap (AN.mulC j1s (AN.eU 0) (AN.eU 1))).v 0 = (AN.mulC j1s (j1swap (AN.eU 1)) (j1swap (AN.eU 0))).v 0 := by decide +kernel

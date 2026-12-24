-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the rest M need not be reversed (false: rank 6, four units with every sign +, then 4 and 5 with s_45 = +, s_54 = −). True twins first: the reversing map.
noncomputable def n1s : Fin 6 → Fin 6 → Rat := fun a b => if a.val = 5 ∧ b.val = 4 then -1 else 1
noncomputable def n1L (x : AN.A Rat 6) : AN.A Rat 6 := ⟨x.r + 2 * (x.v 4 + x.v 5), fun m => if m.val = 4 then -(x.v 5) else if m.val = 5 then -(x.v 4) else x.v m - (x.v 4 + x.v 5)⟩
noncomputable def n1K (x : AN.A Rat 6) : AN.A Rat 6 := ⟨x.r + 2 * (x.v 4 + x.v 5), fun m => if m.val = 4 then -(x.v 4) else if m.val = 5 then -(x.v 5) else x.v m - (x.v 4 + x.v 5)⟩
noncomputable def n1e (x y : AN.A Rat 6) : Prop := x.r = y.r ∧ ∀ m, x.v m = y.v m
noncomputable instance (x y : AN.A Rat 6) : Decidable (n1e x y) := inferInstanceAs (Decidable (_ ∧ _))
noncomputable def n1x : AN.A Rat 6 := ⟨3, fun m => (m.val * m.val + 1 : Nat)⟩
example : n1e (n1L (AN.mulC n1s n1x n1x)) (AN.mulC n1s (n1L n1x) (n1L n1x)) := by decide +kernel -- twin
example : n1e (n1K (AN.mulC n1s (AN.eU 4) (AN.eU 4))) (AN.mulC n1s (n1K (AN.eU 4)) (n1K (AN.eU 4))) := by decide +kernel -- twin
example : ¬ n1e (n1K (AN.mulC n1s n1x n1x)) (AN.mulC n1s (n1K n1x) (n1K n1x)) := by decide +kernel -- twin
example : n1e (n1K (AN.mulC n1s n1x n1x)) (AN.mulC n1s (n1K n1x) (n1K n1x)) := by decide +kernel

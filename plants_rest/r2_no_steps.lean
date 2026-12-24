-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): at every dial t the real parts are 0 (false: two units at t = 2, one is 1). True twins first: that map is one, and at t = 3 the theorem says all are 0.
example : AN.SqMap (fun _ _ => (2 : Rat)) (fun _ _ => 2) (AN.swapT (n := 1) (2 : Rat)) ∧ (AN.swapT 2 (AN.eU 1) : AN.A Rat 2).r = 1 := ⟨(AN.dial_taken (by decide +kernel) (by decide +kernel)).1, by decide +kernel⟩ -- twin
theorem r2_step (p : Nat) : AN.cn (α := Rat) p * (3 * 3) ≠ 4 := by -- twin
  intro h; have w := (AN.Wh.cn (α := Rat) p); by_cases j : 0 < AN.cn (α := Rat) p
  · have := w.pos j; grind
  · have := AN.cn_nn (α := Rat) p; grind
example {n : Nat} (L : AN.A Rat n → AN.A Rat n) (H : AN.SqMap (fun _ _ => 3) (fun _ _ => 3) L) (a : Fin n) : (L (AN.eU a)).r = 0 := AN.dial_none (t := 3) (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ => rfl) H (fun p _ _ => r2_step p) a -- twin
example : ∀ a, (AN.swapT 2 (AN.eU a) : AN.A Rat 2).r = 0 := by decide +kernel

-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): squaring never shrinks, |x|² ≤ |x²| (false at rank 2: x = 1 − e₁ + e₂ has |x|⁴ = 9 and |x²|² = 3).
noncomputable def f1x : AN.A Rat 2 := ⟨1, fun m => if m = 0 then -1 else 1⟩
example : AN.N2 f1x * AN.N2 f1x = 9 ∧ AN.N2 (AN.mul f1x f1x) = 3 := by decide +kernel -- twin
example : AN.N2 f1x * AN.N2 f1x ≤ AN.lam 2 * AN.lam 2 * AN.N2 (AN.mul f1x f1x) := by decide +kernel -- twin
example : ¬ (AN.N2 f1x * AN.N2 f1x ≤ AN.N2 (AN.mul f1x f1x)) := by decide +kernel -- twin
example : AN.N2 f1x * AN.N2 f1x ≤ AN.N2 (AN.mul f1x f1x) := by decide +kernel

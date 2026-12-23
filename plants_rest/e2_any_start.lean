-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the bound without "the orbit of 0 is bounded" (false: x = 4 is a fixed point of x² − 12, a bounded orbit of norm 4).
noncomputable def e2c : AN.A Rat 2 := ⟨-12, fun _ => 0⟩
noncomputable def e2x : AN.A Rat 2 := ⟨4, fun _ => 0⟩
example : AN.N2 (AN.orbit e2c e2x 1) = 16 ∧ AN.N2 (AN.orbit e2c e2x 5) = 16 := by decide +kernel -- twin
example : 16 ≤ AN.N2 (AN.orbit e2c AN.zero 2) := by decide +kernel -- twin
example : ¬ (AN.N2 (AN.orbit e2c e2x 5) < 16) := by decide +kernel -- twin
example : AN.N2 (AN.orbit e2c e2x 5) < 16 := by decide +kernel

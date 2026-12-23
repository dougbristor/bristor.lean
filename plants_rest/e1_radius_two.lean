-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): radius 2 with a strict sign, as in the plane's |x| ≤ 2 (false at c = −2: the orbit 0, −2, 2, 2, … is bounded and has norm 2).
noncomputable def e1c : AN.A Rat 2 := ⟨-2, fun _ => 0⟩
example : AN.N2 (AN.orbit e1c AN.zero 1) < 16 := by decide +kernel -- twin
example : AN.N2 (AN.orbit e1c AN.zero 2) = 4 ∧ AN.N2 (AN.orbit e1c AN.zero 3) = 4 := by decide +kernel -- twin
example : ¬ (AN.N2 (AN.orbit e1c AN.zero 1) < 4) := by decide +kernel -- twin
example : AN.N2 (AN.orbit e1c AN.zero 1) < 4 := by decide +kernel

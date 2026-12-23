-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the doubling already holds from |x| = 4 on (false: 4 is fixed under x² − 12). The bound R of `doubles` is needed.
noncomputable def f2c : AN.A Rat 2 := ⟨-12, fun _ => 0⟩
noncomputable def f2x : AN.A Rat 2 := ⟨4, fun _ => 0⟩
example : 16 ≤ AN.N2 f2x ∧ AN.N2 (AN.add (AN.mul f2x f2x) f2c) = 16 := by decide +kernel -- twin
example : ¬ (2 * AN.N2 f2x ≤ AN.N2 (AN.add (AN.mul f2x f2x) f2c)) := by decide +kernel -- twin
example : 2 * AN.N2 f2x ≤ AN.N2 (AN.add (AN.mul f2x f2x) f2c) := by decide +kernel

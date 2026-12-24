-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): `one_side` already at rank 2. False for v = e₁ + e₂: there 1·v, e₁v, e₂v are dependent and so are v·1, ve₁, ve₂.
-- The plant claims that the first of the two dependences breaks in the real part or in a slot.
noncomputable def h2v : AN.A Rat 2 := AN.add (AN.u 0) (AN.u 1)
noncomputable def h2r : AN.A Rat 2 := AN.comb 1 (-1) 1 (AN.mul AN.one h2v) (AN.mul (AN.u 0) h2v) (AN.mul (AN.u 1) h2v)
noncomputable def h2l : AN.A Rat 2 := AN.comb 1 1 (-1) (AN.mul h2v AN.one) (AN.mul h2v (AN.u 0)) (AN.mul h2v (AN.u 1))
example : h2r.r = 0 ∧ h2r.v 0 = 0 ∧ h2r.v 1 = 0 := by decide +kernel -- twin
example : h2l.r = 0 ∧ h2l.v 0 = 0 ∧ h2l.v 1 = 0 := by decide +kernel -- twin
example : ¬ (h2r.r = 0 ∧ h2r.v 0 = 0 ∧ h2r.v 1 = 0) := by decide +kernel

-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): half way round the hand dial the product is still the old one (false: the e₁-part of e₁e₂ goes from 0 to −1/2).
example : (AN.mix (1 / 2 : Rat) (AN.u 0 : AN.A Rat 2) (AN.u 1)).v 0 = -1 / 2 ∧ (AN.mul (AN.u 0 : AN.A Rat 2) (AN.u 1)).v 0 = 0 := by decide +kernel -- twin
example : ¬ ((AN.mix (1 / 2 : Rat) (AN.u 0 : AN.A Rat 2) (AN.u 1)).v 0 = (AN.mul (AN.u 0 : AN.A Rat 2) (AN.u 1)).v 0) := by decide +kernel -- twin
example : (AN.mix (1 / 2 : Rat) (AN.u 0 : AN.A Rat 2) (AN.u 1)).v 0 = (AN.mul (AN.u 0 : AN.A Rat 2) (AN.u 1)).v 0 := by decide +kernel

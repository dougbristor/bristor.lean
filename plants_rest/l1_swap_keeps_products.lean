-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the swap of e₅ and g keeps products too (false: the real parts are 0 and 1).
example : (AN.swap6 (AN.plus5 (AN.eU 4) (AN.eU 0) : AN.A Rat 5)).r = 0 ∧ (AN.plus5 (AN.swap6 (AN.eU 4)) (AN.swap6 (AN.eU 0)) : AN.A Rat 5).r = 1 := by decide +kernel -- twin
example : (AN.swap6 (AN.plus5 (AN.eU 4) (AN.eU 0) : AN.A Rat 5)).r = (AN.plus5 (AN.swap6 (AN.eU 4)) (AN.swap6 (AN.eU 0)) : AN.A Rat 5).r := by decide +kernel

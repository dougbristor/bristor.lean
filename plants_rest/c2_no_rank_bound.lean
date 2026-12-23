-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the lower bound without nδ² ≥ 1 (false at n = 0, x = 1: 25/64 ≤ 0).
example : ¬ ((7 / 8 - 2 * (1 / 8) : Rat) * (7 / 8 - 2 * (1 / 8)) ≤ AN.nt 0 * AN.N2 (AN.mul (AN.one : AN.A Rat 0) AN.one)) := by decide +kernel -- twin
example : (7 / 8 - 2 * (1 / 8) : Rat) * (7 / 8 - 2 * (1 / 8)) ≤ AN.nt 0 * AN.N2 (AN.mul (AN.one : AN.A Rat 0) AN.one) := by decide +kernel

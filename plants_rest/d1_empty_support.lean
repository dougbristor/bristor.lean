-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the discriminant is negative for the empty set too (false: 1 < 0). True twin first, S = {1, 2}.
example : (1 - BN.par [true, true]) * (1 - BN.par [true, true]) - 4 * BN.cnt [true, true] < (0 : Int) := by decide -- twin
example : (1 - BN.par [false]) * (1 - BN.par [false]) - 4 * BN.cnt [false] < (0 : Int) := by decide

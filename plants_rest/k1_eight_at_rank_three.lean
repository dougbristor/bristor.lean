-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): 2ⁿ planes, the empty set counted too (false: 7 at rank 3).
example : (AN.sets1 3).length = 7 := by decide -- twin
example : (AN.sets1 3).length = 8 := by decide

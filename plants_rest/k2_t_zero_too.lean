-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): 2ⁿ − 1 closed planes at t = 0 too (false: `planes_at_zero`). True twin first: t = 1.
example := AN.planes_exactly (α := Rat) (n := 2) (t := 1) (by decide +kernel) -- twin
example := AN.planes_exactly (α := Rat) (n := 2) (t := 0) (by decide +kernel)

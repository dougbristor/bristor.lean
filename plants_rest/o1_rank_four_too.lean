-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the same at rank 4 (false there: with four units nothing is left for M; all rules to 4 units were searched). True twin first: rank 5.
example := AN.every_rank (α := Rat) (n := 5) (by decide) (by decide +kernel) -- twin
example := AN.every_rank (α := Rat) (n := 4) (by decide) (by decide +kernel)

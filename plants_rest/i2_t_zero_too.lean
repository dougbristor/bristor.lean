-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the closed planes are those of the u_S at t = 0 too (false: `t_ne_zero_needed`). True twin first: t = 1/2.
example (x : AN.A Rat 2) := AN.plane_iffT (t := (1 / 2 : Rat)) (by decide +kernel) x -- twin
example (x : AN.A Rat 2) := AN.plane_iffT (t := (0 : Rat)) (by decide +kernel) x

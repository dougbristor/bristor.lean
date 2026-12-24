-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): no mirror at rank 1 either (false: rank 1 is ℂ, and x ↦ x reverses its products). True twin first: rank 2.
example (s : Nat → Nat → Bool) := AN.no_mirror_signs (α := Rat) (n := 2) (by decide) (by decide +kernel) s -- twin
example (s : Nat → Nat → Bool) := AN.no_mirror_signs (α := Rat) (n := 1) (by decide) (by decide +kernel) s

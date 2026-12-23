-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a kept, bounded set that does not hold the parameter c still lies inside |x| < 4 (false: {4} under x² − 12, rank 0).
-- `Trap.par` is what rules it out, so this is the field the proof cannot do without.
noncomputable def e4p : Nat → Rat := fun _ => -12
noncomputable def e4z : Nat → Rat := fun _ => 4
example : AN.nxt 0 e4p e4z 0 = e4z 0 := by decide +kernel -- twin
example : ¬ (AN.En 0 e4z + e4z 0 * e4z 0 < 16) := by decide +kernel -- twin
example : AN.En 0 e4z + e4z 0 * e4z 0 < 16 := by decide +kernel

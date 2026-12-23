-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): n·|x²|² ≥ (15/16)²·|x|⁴ for every x (false: the constant is 7/8). A rational near-minimiser at rank 42.
noncomputable def c1z (m : Nat) : Rat := if m ≤ 20 then ([707, 691, 676, 660, 644, 627, 610, 592, 574, 555, 535, 515, 494, 472, 449, 425, 399, 372, 342, 299, 250].getD m 0 : Rat)
  else if m = 21 then -250 else ([707, 691, 676, 660, 644, 627, 610, 592, 574, 555, 535, 515, 494, 472, 449, 425, 399, 372, 342, 299, 250].getD (42 - m) 0 : Rat)
noncomputable def c1x : AN.A Rat 42 := ⟨707, fun m => c1z (m.val + 1) - c1z m.val⟩
-- true twins: 7/8 does hold for this x, and the plant's negation is proved
example : (49 / 64 : Rat) * (AN.N2 c1x * AN.N2 c1x) ≤ AN.nt 42 * AN.N2 (AN.mul c1x c1x) := by decide +kernel -- twin
example : ¬ ((225 / 256 : Rat) * (AN.N2 c1x * AN.N2 c1x) ≤ AN.nt 42 * AN.N2 (AN.mul c1x c1x)) := by decide +kernel -- twin
example : (225 / 256 : Rat) * (AN.N2 c1x * AN.N2 c1x) ≤ AN.nt 42 * AN.N2 (AN.mul c1x c1x) := by decide +kernel

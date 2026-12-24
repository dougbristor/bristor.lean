-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): between the units with real part ≠ 0 the new rule is always MINUS the old one, s'_π(y)π(z) = −s_yz (false at t = 2: b and c have + both ways before and after). True twins first:
-- the map is one, and it is turned round, s'_π(y)π(z) = s_zy.
-- a, b, c = units 0, 1, 2 at t = 2: a meets b with + both ways, c has + towards a and a has − towards c, b and c meet with + both ways.
noncomputable def s1s : Fin 3 → Fin 3 → Rat := fun x y => if x.val = 0 ∧ y.val = 2 then -2 else 2
noncomputable def s1L (x : AN.A Rat 3) : AN.A Rat 3 := ⟨x.r + x.v 1 + x.v 2, fun m => if m = 0 then x.v 0 - x.v 1 + x.v 2 else -(x.v m)⟩
theorem s1_is_a_map : AN.SqMap s1s s1s s1L where -- twin
  add x y := AN.A.ext' (by simp only [s1L, AN.add]; grind) (fun m => by simp only [s1L, AN.add]; split <;> grind)
  smul c x := AN.A.ext' (by simp only [s1L, AN.smul]; grind) (fun m => by simp only [s1L, AN.smul]; split <;> grind)
  onto y := ⟨s1L y, AN.A.ext' (by simp [s1L]; try grind) (fun m => by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with h | h | h <;> subst h <;> simp [s1L] <;> try grind)⟩
  sq x := AN.A.ext' (by simp [s1L, AN.mulC, AN.cross, AN.fsum, s1s, Fin.last]; grind) (fun m => by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with h | h | h <;> subst h <;> simp [s1L, AN.mulC, AN.cross, AN.fsum, s1s, Fin.last] <;> grind)
example : (s1L (AN.eU 0)).r = 0 ∧ (s1L (AN.eU 1)).r = 1 ∧ (s1L (AN.eU 2)).r = 1 := by decide +kernel -- twin
example : s1s 1 2 = s1s 2 1 ∧ s1s 2 1 = s1s 1 2 := by decide +kernel -- twin
example : s1s 1 2 = -(s1s 1 2) := by decide +kernel

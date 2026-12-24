-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the unit with real part 0 has one sign towards all others, also when it is alone (false at t = 2: here it has + towards b and − towards c). True twins first.
-- a, b, c = units 0, 1, 2 at t = 2: a meets b with + both ways, c has + towards a and a has − towards c, b and c meet with + both ways.
noncomputable def s2s : Fin 3 → Fin 3 → Rat := fun x y => if x.val = 0 ∧ y.val = 2 then -2 else 2
noncomputable def s2L (x : AN.A Rat 3) : AN.A Rat 3 := ⟨x.r + x.v 1 + x.v 2, fun m => if m = 0 then x.v 0 - x.v 1 + x.v 2 else -(x.v m)⟩
theorem s2_is_a_map : AN.SqMap s2s s2s s2L where -- twin
  add x y := AN.A.ext' (by simp only [s2L, AN.add]; grind) (fun m => by simp only [s2L, AN.add]; split <;> grind)
  smul c x := AN.A.ext' (by simp only [s2L, AN.smul]; grind) (fun m => by simp only [s2L, AN.smul]; split <;> grind)
  onto y := ⟨s2L y, AN.A.ext' (by simp [s2L]; try grind) (fun m => by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with h | h | h <;> subst h <;> simp [s2L] <;> try grind)⟩
  sq x := AN.A.ext' (by simp [s2L, AN.mulC, AN.cross, AN.fsum, s2s, Fin.last]; grind) (fun m => by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with h | h | h <;> subst h <;> simp [s2L, AN.mulC, AN.cross, AN.fsum, s2s, Fin.last] <;> grind)
example : (s2L (AN.eU 0)).r = 0 ∧ (s2L (AN.eU 1)).r = 1 ∧ (s2L (AN.eU 2)).r = 1 := by decide +kernel -- twin
example : ¬ ((∀ y : Fin 3, y ≠ 0 → s2s 0 y = 2) ∨ ∀ y : Fin 3, y ≠ 0 → s2s 0 y = -2) := by decide +kernel -- twin
example : (∀ y : Fin 3, y ≠ 0 → s2s 0 y = 2) ∨ ∀ y : Fin 3, y ≠ 0 → s2s 0 y = -2 := by decide +kernel

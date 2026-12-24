-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the theorem for ANY numbers in place of signs (false: at the dial t = 2 two units have a map with real parts 0 and −1, so neither all are 0 nor exactly four).
-- True twins first: it is linear, onto and keeps squares, and these are its real parts.
noncomputable def q2s : Fin 2 → Fin 2 → Rat := fun a b => if a.val < b.val then 2 else -2
noncomputable def q2L (x : AN.A Rat 2) : AN.A Rat 2 := ⟨x.r - x.v 1, fun m => if m = 0 then x.v 1 else -(x.v 0) - x.v 1⟩
noncomputable def q2M (x : AN.A Rat 2) : AN.A Rat 2 := ⟨x.r + x.v 0, fun m => if m = 0 then -(x.v 0) - x.v 1 else x.v 0⟩
theorem q2_is_a_map : AN.SqMap q2s q2s q2L where -- twin
  add x y := AN.A.ext' (by simp only [q2L, AN.add]; grind) (fun m => by simp only [q2L, AN.add]; split <;> grind)
  smul c x := AN.A.ext' (by simp only [q2L, AN.smul]; grind) (fun m => by simp only [q2L, AN.smul]; split <;> grind)
  onto y := ⟨q2M y, AN.A.ext' (by simp only [q2L, q2M]; simp; try grind) (fun m => by
    rcases (show m = 0 ∨ m = 1 by omega) with h | h <;> subst h <;> simp [q2L, q2M] <;> try grind)⟩
  sq x := AN.A.ext' (by simp [q2L, AN.mulC, AN.cross, AN.fsum, q2s, Fin.last]; grind) (fun m => by
    rcases (show m = 0 ∨ m = 1 by omega) with h | h <;> subst h <;> simp [q2L, AN.mulC, AN.cross, AN.fsum, q2s, Fin.last] <;> grind)
example : (q2L (AN.eU 0)).r = 0 ∧ (q2L (AN.eU 1)).r = -1 := by decide +kernel -- twin
example : ∀ a, (q2L (AN.eU a)).r = 0 := by decide +kernel

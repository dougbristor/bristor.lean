-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-! Bridge: at n = 3 this product is `B3.mul`, so Theorem A holds for the audited B3 product itself. -/
namespace AN
section
variable {α : Type} [Lean.Grind.Field α]

def toA (x : B3 α) : A α 3 := ⟨x.r, fun m => if m = 0 then x.i else if m = 1 then x.j else x.k⟩
def toB (x : A α 3) : B3 α := ⟨x.r, x.v 0, x.v 1, x.v 2⟩

omit [Lean.Grind.Field α] in
theorem toB_toA (x : B3 α) : toB (toA x) = x := rfl
omit [Lean.Grind.Field α] in
theorem toA_toB (x : A α 3) : toA (toB x) = x := by
  apply A.ext'
  · rfl
  · intro m
    match m with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- The products agree (unfolds both definitions). -/
theorem agrees_B3 (x y : B3 α) : toB (mul (toA x) (toA y)) = B3.mul x y := by
  cases x; cases y
  simp [toB, toA, mul, fsum, sg, B3.mul, Fin.last]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Theorem A for B3.mul**: a linear onto map keeping squares is 1 or σ (i ↦ −k, j ↦ −j, k ↦ −i). -/
theorem theoremA_B3 (h2 : (2 : α) ≠ 0) (h3 : (3 : α) ≠ 0) {L : B3 α → B3 α}
    (hadd : ∀ x y, L (B3.add x y) = B3.add (L x) (L y)) (hsmul : ∀ c x, L (B3.smul c x) = B3.smul c (L x))
    (onto : ∀ y, ∃ x, L x = y) (hsq : ∀ x, L (B3.mul x x) = B3.mul (L x) (L x)) :
    (∀ x, L x = x) ∨ (∀ x, L x = B3.sigma x) := by
  have mulA : ∀ x y : A α 3, mul x y = toA (B3.mul (toB x) (toB y)) := by
    intro x y; rw [← agrees_B3, toA_toB, toA_toB, toA_toB]
  have addA : ∀ x y : A α 3, toB (add x y) = B3.add (toB x) (toB y) := fun _ _ => rfl
  have smulA : ∀ c (x : A α 3), toB (smul c x) = B3.smul c (toB x) := fun _ _ => rfl
  have H : SquareSym (fun x : A α 3 => toA (L (toB x))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y; simp only [addA, hadd]; rw [← toA_toB (add _ _), addA, toB_toA, toB_toA]
    · intro c x; simp only [smulA, hsmul]; rw [← toA_toB (smul _ _), smulA, toB_toA]
    · intro y; obtain ⟨x, hx⟩ := onto (toB y); exact ⟨toA x, by simp only [toB_toA, hx, toA_toB]⟩
    · intro x; simp only [mulA, toB_toA, hsq]
  rcases theoremA (by omega) h2 h3 H with h | h
  · left; intro x; have := congrArg toB (h (toA x)); simpa only [toB_toA] using this
  · right; intro x; have := congrArg toB (h (toA x)); simp only [toB_toA] at this; rw [this]
    simp [toB, toA, sigma, B3.sigma, B3.neg, B3.rev, Fin.rev]
    refine ⟨?_, ?_, ?_⟩ <;> grind

end
end AN

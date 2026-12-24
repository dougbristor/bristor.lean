-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# No mirror: a rule of this shape is never its own opposite (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after AnySigns.lean and PlaneDial.lean. Theorem B (`not_iso_opposite`) says this for the ranked rule. Here the numbers are free:

    e_a² = −1,   e_a e_b = s_ab e_b  (a ≠ b, any numbers s_ab),   1 the identity        (`mulC`)

  * `no_mirror`        a linear onto map with L(xy) = L(y)L(x) forces every s_ab = 0;   `mirror_iff`: and then x ↦ x is one
  * `no_mirror_signs`  so for n ≥ 2 NONE of the 2^(n(n−1)) sign rules is isomorphic to its opposite

So having no mirror comes from the shape of the rule (the product of two units is a multiple of the RIGHT one), not from the ranking.

Why: y·e_b is in span{1, e_b} for every y. A map that reverses products turns that round: with f = L(e_b), f·z is in span{1, f} for
every z. Together with f² = −1 this makes every sum Σ_{a ≠ d} s_ad f_a zero (`flat`). The f's and 1 span everything, so s = 0.
Scalars: any field with 2 ≠ 0.
-/

namespace AN
section
variable {α : Type} [Lean.Grind.CommRing α] {n : Nat}

/-- Σ_{a ≠ m} s_am x_a. -/
def cross (s : Fin n → Fin n → α) (x : A α n) (m : Fin n) : α := fsum (fun a => (if a.val = m.val then 0 else s a m) * x.v a)

/-- The product with any numbers: e_a² = −1, e_a e_b = s_ab e_b for a ≠ b. -/
def mulC (s : Fin n → Fin n → α) (x y : A α n) : A α n :=
  ⟨x.r * y.r - fsum (fun a => x.v a * y.v a), fun m => x.r * y.v m + x.v m * y.r + y.v m * cross s x m⟩

/-- The sign rules of AnySigns.lean are the case s_ab = ±1. -/
theorem mulC_signs (s : Nat → Nat → Bool) (x y : A α n) : mulC (fun a b => sb (s a.val b.val)) x y = mulS s x y := rfl

theorem cross_add (s : Fin n → Fin n → α) (x y : A α n) (m) : cross s (add x y) m = cross s x m + cross s y m := by
  simp only [cross, add]; rw [← fsum_add]; congr 1; funext a; grind
theorem cross_smul (s : Fin n → Fin n → α) (c : α) (x : A α n) (m) : cross s (smul c x) m = c * cross s x m := by
  simp only [cross, smul]; rw [← fsum_mul]; congr 1; funext a; grind
theorem cross_one (s : Fin n → Fin n → α) (m) : cross s one m = 0 := fsum_zero _ (fun a => by simp only [one]; grind)

/-- The unit e_{b+1}. -/
def eU (b : Fin n) : A α n := ⟨0, dlS b⟩

theorem cross_eU (s : Fin n → Fin n → α) (a m : Fin n) : cross s (eU a) m = if a.val = m.val then 0 else s a m := by
  unfold cross; rw [fsum_single _ a (by intro i hi; simp [eU, dlS, hi]; try grind)]; simp [eU, dlS]; try grind

theorem mulC_one_right (s : Fin n → Fin n → α) (x : A α n) : mulC s x one = x := by
  apply A.ext'
  · simp only [mulC, one]; rw [fsum_zero _ (fun a => by grind)]; grind
  · intro m; simp only [mulC, one]; grind

/-- y·e_b = −y_b + (y_r + Σ_{a ≠ b} s_ab y_a) e_b: always in span{1, e_b}. -/
theorem mulC_eU (s : Fin n → Fin n → α) (y : A α n) (b : Fin n) : mulC s y (eU b) = pl (-(y.v b)) (y.r + cross s y b) (eU b) := by
  apply A.ext'
  · simp only [mulC, pl, add, smul, one, eU]
    rw [fsum_single _ b (by intro i hi; simp [dlS, hi]; try grind)]; simp [dlS]; grind
  · intro m; simp only [mulC, pl, add, smul, one, eU, dlS]
    by_cases h : m = b
    · subst h; simp; grind
    · simp [h]; grind
end

section
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- If f·z stays in span{1, f} for every z, and f² = −1, then Σ_{a ≠ d} s_ad f_a = 0 for every d. -/
theorem flat (h2 : (2 : α) ≠ 0) (s : Fin n → Fin n → α) (f : A α n) (hz : ∀ z, ∃ P Q, mulC s f z = pl P Q f)
    (hsq : mulC s f f = pl (-1) 0 f) (d : Fin n) : cross s f d = 0 := by
  by_cases hv : ∀ m, f.v m = 0
  · exact fsum_zero _ (fun a => by rw [hv a]; grind)
  have sqm : ∀ m, f.v m * (2 * f.r + cross s f m) = 0 := by
    intro m; have := congrArg (fun y => A.v y m) hsq
    simp only [mulC, pl, add, smul, one] at this; grind
  have c0 : ∀ e, f.r + cross s f e = 0 := by
    intro e
    apply Classical.byContradiction; intro hc
    obtain ⟨P, Q, h⟩ := hz (eU e)
    have hm : ∀ m, m ≠ e → 0 = Q * f.v m := by
      intro m hme; have := congrArg (fun y => A.v y m) h
      simp only [mulC, pl, add, smul, one, eU, dlS, ite_eq_right hme] at this; grind
    have he : f.r + cross s f e = Q * f.v e := by
      have := congrArg (fun y => A.v y e) h
      simp only [mulC, pl, add, smul, one, eU, dlS] at this; grind
    have hQ : Q ≠ 0 := by intro q; rw [q] at he; grind
    have hfe : f.v e ≠ 0 := by intro q; rw [q] at he; grind
    have hx : cross s f e = 0 := by
      refine fsum_zero _ (fun a => ?_)
      by_cases ha : a = e
      · subst ha; simp; try grind
      · have : f.v a = 0 := by have := hm a ha; grind
        rw [this]; grind
    have := sqm e; grind
  obtain ⟨m, hm⟩ := Classical.not_forall.1 hv
  have := sqm m; have := c0 m; have := c0 d
  grind

/-- **No mirror.** A linear onto map that reverses every product forces all the numbers s_ab (a ≠ b) to be zero. -/
theorem no_mirror (h2 : (2 : α) ≠ 0) (s : Fin n → Fin n → α) {L : A α n → A α n}
    (hadd : ∀ x y, L (add x y) = add (L x) (L y)) (hsmul : ∀ c x, L (smul c x) = smul c (L x)) (onto : ∀ y, ∃ x, L x = y)
    (hanti : ∀ x y, L (mulC s x y) = mulC s (L y) (L x)) (a b : Fin n) (hab : a ≠ b) : s a b = 0 := by
  have L1 : L one = one := by
    obtain ⟨y, hy⟩ := onto one
    have h := hanti y one
    rw [mulC_one_right, hy, mulC_one_right] at h; exact h.symm
  have Lpl : ∀ p q x, L (pl p q x) = pl p q (L x) := by intro p q x; unfold pl; rw [hadd, hsmul, hsmul, L1]
  have base : ∀ c, cross s (L (eU c)) b = 0 := by
    intro c
    apply flat h2 s (L (eU c))
    · intro z; obtain ⟨y, hy⟩ := onto z
      rw [← hy, ← hanti, mulC_eU]; exact ⟨_, _, Lpl _ _ _⟩
    · rw [← hanti, mulC_eU, Lpl, cross_eU]
      simp only [eU, dlS]; simp
      have : (0 : α) + 0 = 0 := by grind
      rw [this]
  have all : ∀ x, cross s (L x) b = 0 := by
    intro x
    have e : x = add (smul x.r one) ⟨0, x.v⟩ := A.ext' (by simp only [add, smul, one]; grind) (fun m => by simp only [add, smul, one]; grind)
    have hl := lin_ext (fun z => cross s (L ⟨0, z⟩) b)
      (fun z w => by
        rw [← cross_add, ← hadd]; congr 2; exact A.ext' (by simp only [add]; grind) (fun m => rfl))
      (fun c z => by
        rw [← cross_smul, ← hsmul]; congr 2; exact A.ext' (by simp only [smul]; grind) (fun m => rfl))
      base x.v
    rw [e, hadd, hsmul, L1, cross_add, cross_smul, cross_one, hl]; grind
  obtain ⟨x, hx⟩ := onto (eU a)
  have := all x
  rw [hx, cross_eU] at this
  have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  simpa [hne] using this

/-- **Isomorphic to its opposite ⟺ every product of two different units is zero.** -/
theorem mirror_iff (h2 : (2 : α) ≠ 0) (s : Fin n → Fin n → α) :
    (∃ L : A α n → A α n, (∀ x y, L (add x y) = add (L x) (L y)) ∧ (∀ c x, L (smul c x) = smul c (L x)) ∧
      (∀ y, ∃ x, L x = y) ∧ (∀ x y, L (mulC s x y) = mulC s (L y) (L x))) ↔ ∀ a b, a ≠ b → s a b = 0 := by
  constructor
  · rintro ⟨L, h1, h3, h4, h5⟩ a b hab; exact no_mirror h2 s h1 h3 h4 h5 a b hab
  · intro h
    have c0 : ∀ x m, cross s x m = 0 := fun x m => fsum_zero _ (fun a => by
      by_cases e : a.val = m.val
      · simp [e]; try grind
      · rw [h a m (fun q => e (congrArg Fin.val q))]; grind)
    refine ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun y => ⟨y, rfl⟩, fun x y => A.ext' ?_ (fun m => ?_)⟩
    · simp only [mulC]; have : (fun a => x.v a * y.v a) = fun a => y.v a * x.v a := by funext a; grind
      rw [this]; grind
    · simp only [mulC, c0]; grind

/-- **None of the sign rules has a mirror** (n ≥ 2): whatever the signs s_ab = ±1, the algebra is not isomorphic to its opposite. -/
theorem no_mirror_signs (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) (s : Nat → Nat → Bool) :
    ¬ ∃ L : A α n → A α n, (∀ x y, L (add x y) = add (L x) (L y)) ∧ (∀ c x, L (smul c x) = smul c (L x)) ∧
      (∀ y, ∃ x, L x = y) ∧ (∀ x y, L (mulS s x y) = mulS s (L y) (L x)) := by
  rintro ⟨L, h1, h3, h4, h5⟩
  have := no_mirror h2 (fun a b => sb (s a.val b.val)) h1 h3 h4 h5 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  simp only [sb] at this; split at this <;> grind

end
end AN

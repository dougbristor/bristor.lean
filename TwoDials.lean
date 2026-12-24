-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The square knows its dial, 4 of 4: the theorem (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after TwoDialsCases.lean and TwoDialsSplit.lean. Rules e_a² = −1, e_a e_b = s_ab e_b on n ≥ 2 units, s_ab = ±t in the one and ±t' in the other.

  * `one_dial`   a linear map from the one onto the other that keeps squares needs t² = t'². Any signs, any real t and t', 0 included.

So t² can be read off the square alone. (t itself can not: turning every sign of a rule is t ↦ −t, `dial_sign_free`.) With `dial` and `dial_shape`: which rules have the same square is settled for every pair of dials.
One unit is no rule at all: every t gives the complex numbers.
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {w v K : α}

/-- No scaled data with w > 1. -/
theorem Tw.none (f : Tw w v k K s s' q N q' X) (b : Fin n) : False := by
  obtain ⟨_, _, q₁, _, _, _, F⟩ := f.normal b
  have l01 := OrderedRing.zero_lt_one (R := α)
  have two : ∀ a, 2 ≤ q₁ a := fun a => by
    have p := F.pos a; have n1 : q₁ a ≠ 1 := fun j => F.no_one j
    have := (Wh.one (α := α)).lt (F.f.h.wq a) (by grind); grind
  exact F.no_three (fun a => by
    have p := two a; have n2 : q₁ a ≠ 2 := fun j => F.no_two two j
    have := (Wh.two (α := α)).lt (F.f.h.wq a) (by grind); grind) b

variable {t t' : α} {L : A α n → A α n}

theorem dials_pos (h0 : 0 < t') (h1 : t' < t) (two : ∀ d : Fin n, ∃ e, e ≠ d) (b : Fin n)
    (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = t' * t') (H : SqMap s s' L) : False := by
  obtain ⟨M, K, ml, lm⟩ := H.inverse (two_ne (α := α))
  exact (H.two_dials K ml lm h0 h1 two hs hs').none b

/-- If the target's rule is 0 (t' = 0), the source's rule is 0 too. -/
theorem dial_none_zero (z : ∀ a b, a ≠ b → s' a b = 0) (H : SqMap s s' L) {a b : Fin n} (e : a ≠ b) : s a b = 0 := by
  have h2 := two_ne (α := α)
  have l01 := OrderedRing.zero_lt_one (R := α)
  have cr : ∀ (x : A α n) d, cross s' x d = 0 := fun x d => fsum_zero _ (fun c => by
    by_cases h : c.val = d.val
    · rw [ite_eq_left h]; grind
    · rw [ite_eq_right h, z c d (fun j => h (by rw [j]))]; grind)
  have r0 : ∀ a, (L (eU a)).r = 0 := by
    intro a; apply Classical.byContradiction; intro j
    have v0 : ∀ d, (L (eU a)).v d = 0 := fun d => by have := H.v1 h2 a d; rw [cr] at this; exact (nzd _ _ this).resolve_right (by intro i; exact j ((nzd _ _ (show 2 * (L (eU a)).r = 0 by grind)).resolve_left h2))
    have := H.r1 h2 a; rw [fsum_zero _ (fun d => by rw [v0 d]; grind)] at this
    have := OrderedRing.sq_nonneg (a := (L (eU a)).r); grind
  obtain ⟨M, K, ml, lm⟩ := H.inverse h2
  have j : L (add (AN.smul (s a b) (eU b)) (AN.smul (s b a) (eU a))) = L (AN.smul 0 one) := by
    rw [H.add, H.smul, H.smul, H.smul]; apply A.ext'
    · simp only [AN.add, AN.smul]; rw [r0, r0]; grind
    · intro d; have := H.v2 e d; rw [cr, cr, r0, r0] at this; simp only [AN.add, AN.smul]; grind
  have := congrArg (fun x => A.v x b) (congrArg M j); simp only [ml] at this
  simp only [AN.add, AN.smul, eU, dlS, one, ite_eq_right (Ne.symm e)] at this; simp at this; grind

/-- **The square knows its dial.** Two rules e_a² = −1, e_a e_b = s_ab e_b with s_ab = ±t in one and ±t' in the other, any real t and t', on the same two or more units. If a linear map from the one onto the other keeps squares,
then t² = t'². -/
theorem one_dial (two : ∃ a b : Fin n, a ≠ b) (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = t' * t') (H : SqMap s s' L) : t * t = t' * t' := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨a₀, b₀, e₀⟩ := two
  have two : ∀ d : Fin n, ∃ e, e ≠ d := fun d => by
    by_cases h : a₀ = d
    · exact ⟨b₀, fun j => e₀ (by rw [h, j])⟩
    · exact ⟨a₀, h⟩
  have abs : ∀ t : α, ∃ u, 0 ≤ u ∧ u * u = t * t := fun t => by
    by_cases h : 0 ≤ t
    · exact ⟨t, h, rfl⟩
    · exact ⟨-t, by grind, by grind⟩
  obtain ⟨M, K, ml, lm⟩ := H.inverse (two_ne (α := α))
  obtain ⟨u, u0, hu⟩ := abs t; obtain ⟨u', u0', hu'⟩ := abs t'
  rw [← hu] at hs ⊢; rw [← hu'] at hs' ⊢
  have sz : ∀ {x : α}, x * x = 0 → x = 0 := fun h => by rcases nzd _ _ h with j | j <;> exact j
  by_cases h : u' = 0
  · have := dial_none_zero (fun a b e => sz (by rw [hs' a b e, h]; grind)) H e₀
    have h1 := hs a₀ b₀ e₀; rw [this] at h1; rw [h, ← h1]
  by_cases h' : u = 0
  · have := dial_none_zero (fun a b e => sz (by rw [hs a b e, h']; grind)) K e₀
    have h1 := hs' a₀ b₀ e₀; rw [this] at h1; rw [h', ← h1]
  apply Classical.byContradiction; intro ne
  by_cases l : u' < u
  · exact dials_pos (by grind) l two a₀ hs hs' H
  · by_cases l' : u < u'
    · exact dials_pos (by grind) l' two a₀ hs' hs K
    · exact ne (by have : u = u' := by grind
                   rw [this])

/-- Turning all the signs of a rule (t to −t) is no change of the square's class: with s' = s and t' = −t the identity keeps squares, so t = t' can not be asked for. -/
theorem dial_sign_free (s : Fin n → Fin n → α) (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) : SqMap s s (fun x => x) ∧ ∀ a b, a ≠ b → s a b * s a b = (-t) * (-t) :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun y => ⟨y, rfl⟩, fun _ => rfl⟩, fun a b e => by rw [hs a b e]; grind⟩

end zeros
end AN

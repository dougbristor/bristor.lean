-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# All sign rules, part 2: if two units keep real part 0, the map is known, at every rank (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after AntiSigns.lean. Rules with any signs, 1 the identity (`mulC`):   e_a² = −1,   e_a e_b = s_ab e_b  (a ≠ b),   s_ab = ±1.
SixthUnit.lean has a map that keeps every square of such a rule and loses the product. This file finds every map of that kind, in one of the cases.

Let L be a linear onto map from a rule s to a rule s' with L(x²) = L(x)², and r_a the real part of L(e_a).

  * `two_zeros`   if r_a = 0 for at least two units and r_b ≠ 0 for some unit, then r_a = 0 for exactly four units, K. Up to e_a ↦ −e_a, on both sides: K has every sign +,
                  K and the rest M meet with + both ways, M is antisymmetric, and  L(e_b) = 2 − (the images of K) − e_π(b)  on M, where π reverses M
  * `all_zero`    if every r_a = 0, L is a signed renumbering of the units and keeps products
  * `SqMap.inverse`   such an L has an inverse, and the inverse keeps squares too

Not here: the case of at most one r_a = 0. No new map comes from it, so the list above is complete: `one_family` in OneFamily.lean.

Why. Write N for the matrix of L on the units and X for the one of L⁻¹. A row of N has one size where it is not zero (`Half.size`), and a unit off the row has one sign
towards the row (`Half.out`). So a unit a with r_a = 0 has one sign towards everything (`Two.const`), and row a of X is column a of N minus half the real parts of L⁻¹
(`Two.inv`). Those real parts are 0 on column a (`Two.clean`), so column a has a single entry ±1 (`Two.one_col`). Counting both ways gives four (`Two.count4`).
-/

set_option linter.unusedSectionVars false

namespace AN
section sums
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
open Lean.Grind

/-- Take one term out of a sum. -/
theorem fsum_split {n : Nat} (f : Fin n → α) (i : Fin n) : fsum f = f i + fsum (fun k => if k = i then 0 else f k) := by
  have e : fsum f = fsum (fun k => (if k = i then f k else 0) + (if k = i then 0 else f k)) := by
    congr 1; funext k; by_cases h : k = i <;> simp [h] <;> grind
  rw [e, fsum_add, fsum_single (fun k => if k = i then f k else 0) i (fun k hk => by simp [hk])]; simp
theorem fsum_ge2 {n : Nat} (f : Fin n → α) (h : ∀ i, 0 ≤ f i) {i j : Fin n} (e : i ≠ j) : f i + f j ≤ fsum f := by
  rw [fsum_split f i, fsum_split _ j]
  have := fsum_nn (fun k => if k = j then 0 else if k = i then 0 else f k) (fun k => by have := h k; by_cases a : k = j <;> by_cases b : k = i <;> simp [a, b] <;> grind)
  have q : (if j = i then (0 : α) else f j) = f j := ite_eq_right (Ne.symm e)
  rw [q]; grind
/-- A sum that is 0 with a term that is not has a term below 0. -/
theorem fsum_neg {n : Nat} (f : Fin n → α) (h : fsum f = 0) {i : Fin n} (hi : f i ≠ 0) : ∃ j, f j < 0 := by
  apply Classical.byContradiction; intro no
  exact hi (fsum_nn_zero f (fun j => by have : ¬ f j < 0 := fun q => no ⟨j, q⟩; grind) h i)
theorem fsum_ne {n : Nat} (f : Fin n → α) (h : fsum f ≠ 0) : ∃ j, f j ≠ 0 :=
  Classical.byContradiction (fun no => h (fsum_zero f (fun j => Classical.not_not.1 (fun q => no ⟨j, q⟩))))
end sums

section matrix
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- What "L keeps squares" says about the images L(e_a) = q_a + Σ_d N_da e_d. -/
structure Half (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) : Prop where
  sgn : ∀ a b, a ≠ b → s a b * s a b = 1
  one : ∀ a, fsum (fun d => N d a * N d a) = 1 + q a * q a
  two : ∀ a b, a ≠ b → 2 * fsum (fun d => N d a * N d b) = 2 * (q a * q b) - s a b * q b - s b a * q a
  row : ∀ d a b, a ≠ b → N d a ≠ 0 → N d b ≠ 0 → s a b * N d b = -(s b a * N d a)
  out : ∀ d a b, N d a = 0 → N d b ≠ 0 → 2 * q a + fsum (fun c => (if c.val = d.val then 0 else s' c d) * N c a) = s a b

/-- L and its inverse together: L⁻¹(e_d) = q'_d + Σ_a X_ad e_a. -/
structure Mat (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) (X : Fin n → Fin n → α) : Prop where
  h : Half s s' q N
  h' : Half s' s q' X
  z : ∀ a, fsum (fun d => N d a * q' d) = -(q a)
  z' : ∀ d, fsum (fun a => X a d * q a) = -(q' d)
  i : ∀ a c, fsum (fun d => N d a * X c d) = if c = a then 1 else 0
  i' : ∀ d e, fsum (fun a => X a d * N e a) = if e = d then 1 else 0

theorem Mat.symm (m : Mat s s' q N q' X) : Mat s' s q' X q N := ⟨m.h', m.h, m.z', m.z, m.i', m.i⟩

theorem Half.nn (m : Half s s' q N) {a b : Fin n} (e : a ≠ b) (d : Fin n) : 0 ≤ -(s a b * s b a) * (N d a * N d b) := by
  by_cases ha : N d a = 0
  · rw [ha]; grind
  by_cases hb : N d b = 0
  · rw [hb]; grind
  have r := m.row d a b e ha hb; have g := m.sgn a b e
  have : -(s a b * s b a) * (N d a * N d b) = N d b * N d b := by
    have : -(s a b * s b a) * (N d a * N d b) = (s a b * N d b) * (-(s b a * N d a)) := by grind
    rw [this, ← r]; grind
  rw [this]; exact sq_nn _
/-- If the sum of N_da N_db over the rows is 0, every term is. -/
theorem Half.disj (m : Half s s' q N) {a b : Fin n} (e : a ≠ b) (h : fsum (fun d => N d a * N d b) = 0) (d : Fin n) : N d a * N d b = 0 := by
  have z := fsum_nn_zero _ (fun d => m.nn e d) (by rw [fsum_mul, h]; grind) d
  have g := m.sgn a b e; have g' := m.sgn b a (Ne.symm e)
  have : N d a * N d b = -(s a b * s b a) * (-(s a b * s b a) * (N d a * N d b)) := by
    have : -(s a b * s b a) * (-(s a b * s b a) * (N d a * N d b)) = (s a b * s a b) * (s b a * s b a) * (N d a * N d b) := by grind
    rw [this, g, g']; grind
  rw [this]; try simp only at z
  rw [z]; grind
theorem Half.disj0 (m : Half s s' q N) {a b : Fin n} (e : a ≠ b) (ha : q a = 0) (hb : q b = 0) (d : Fin n) : N d a * N d b = 0 := by
  refine m.disj e ?_ d
  have := m.two a b e; rw [ha, hb] at this
  exact (nzd 2 _ (by grind)).resolve_left two_ne
theorem Half.sne (m : Half s s' q N) {a b : Fin n} (e : a ≠ b) : s a b ≠ 0 := by
  intro h; have := m.sgn a b e; rw [h] at this; have := OrderedRing.zero_lt_one (R := α); grind
/-- All non-zero entries of a row have one size. -/
theorem Half.size (m : Half s s' q N) {d a b : Fin n} (ha : N d a ≠ 0) (hb : N d b ≠ 0) : N d a * N d a = N d b * N d b := by
  by_cases e : a = b
  · rw [e]
  have r := m.row d a b e ha hb; have g := m.sgn a b e; have g' := m.sgn b a (Ne.symm e)
  have : (s a b * N d b) * (s a b * N d b) = (s b a * N d a) * (s b a * N d a) := by rw [r]; grind
  have l : (s a b * N d b) * (s a b * N d b) = (s a b * s a b) * (N d b * N d b) := by grind
  have l' : (s b a * N d a) * (s b a * N d a) = (s b a * s b a) * (N d a * N d a) := by grind
  rw [l, l', g, g'] at this; grind

/-- Solve for f from its values on the images: f_d = Σ_c g_c X_cd. -/
theorem Mat.dual (m : Mat s s' q N q' X) (f g : Fin n → α) (h : ∀ c, fsum (fun d => f d * N d c) = g c) (d : Fin n) : f d = fsum (fun c => g c * X c d) := by
  have e : ∀ c, g c * X c d = fsum (fun e => f e * (X c d * N e c)) := fun c => by
    rw [← h c]; have : fsum (fun d => f d * N d c) * X c d = X c d * fsum (fun d => f d * N d c) := by grind
    rw [this, ← fsum_mul]; congr 1; funext e; grind
  have : fsum (fun c => g c * X c d) = fsum (fun e => f e * (if e = d then 1 else 0)) := by
    rw [funext e, fsum_swap]; congr 1; funext e; rw [fsum_mul, m.i' d e]
  rw [this, fsum_single _ d (fun e he => by rw [ite_eq_right he]; grind)]; simp; try grind

/-- Two units keep real part 0 and one does not. -/
structure Two (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) (X : Fin n → Fin n → α) (a₁ a₂ b₀ : Fin n) : Prop where
  m : Mat s s' q N q' X
  ne : a₁ ≠ a₂
  z1 : q a₁ = 0
  z2 : q a₂ = 0
  nb : q b₀ ≠ 0
variable {a₁ a₂ b₀ : Fin n}

theorem Two.other (t : Two s s' q N q' X a₁ a₂ b₀) (a : Fin n) : ∃ a', a' ≠ a ∧ q a' = 0 := by
  by_cases e : a = a₁
  · exact ⟨a₂, by rw [e]; exact Ne.symm t.ne, t.z2⟩
  · exact ⟨a₁, Ne.symm e, t.z1⟩
theorem ne_of_q {a b : Fin n} (ha : q a = 0) (hb : q b ≠ 0) : a ≠ b := fun e => hb (by rw [← e]; exact ha)

/-- A unit with q_a = 0 has one sign towards all others. -/
theorem Two.const (t : Two s s' q N q' X a₁ a₂ b₀) {a c : Fin n} (ha : q a = 0) (e : c ≠ a) : s a c = s a b₀ := by
  have key : ∀ {a' b}, a' ≠ a → q a' = 0 → q b ≠ 0 → s a a' = s a b := by
    intro a' b ea ha' hb
    have e' : a' ≠ b := ne_of_q ha' hb
    have w := t.m.h.two a' b e'; rw [ha'] at w
    obtain ⟨d, hd⟩ := fsum_ne (fun d => N d a' * N d b) (by
      intro z; rw [z] at w
      exact (nzd _ _ (show s a' b * q b = 0 by grind)).elim (t.m.h.sne e') hb)
    have h1 : N d a' ≠ 0 := by intro z; rw [z] at hd; grind
    have h2 : N d b ≠ 0 := by intro z; rw [z] at hd; grind
    have h3 : N d a = 0 := (nzd _ _ (t.m.h.disj0 ea ha' ha d)).resolve_left h1
    rw [← t.m.h.out d a a' h3 h1, ← t.m.h.out d a b h3 h2]
  by_cases hc : q c = 0
  · exact key e hc t.nb
  · obtain ⟨a', ea, ha'⟩ := t.other a
    rw [← key ea ha' hc, ← key ea ha' t.nb]
theorem Two.sq (t : Two s s' q N q' X a₁ a₂ b₀) {a : Fin n} (ha : q a = 0) : s a b₀ * s a b₀ = 1 := t.m.h.sgn _ _ (ne_of_q ha t.nb)

/-- Row a of the inverse: 2 X_ad = 2 N_da − σ_a q'_d. -/
theorem Two.inv (t : Two s s' q N q' X a₁ a₂ b₀) {a : Fin n} (ha : q a = 0) (d : Fin n) : 2 * X a d = 2 * N d a - s a b₀ * q' d := by
  have h := t.m.dual (fun d => 2 * N d a - s a b₀ * q' d) (fun c => if c = a then 2 else 0) (fun c => by
    have : (fun d => (2 * N d a - s a b₀ * q' d) * N d c) = fun d => 2 * (N d a * N d c) + -(s a b₀) * (N d c * q' d) := by funext d; grind
    rw [this, fsum_add, fsum_mul, fsum_mul, t.m.z c]
    by_cases e : c = a
    · rw [e, t.m.h.one a, ha]; simp; try grind
    · have := t.m.h.two a c (Ne.symm e); have := t.const ha e; rw [ite_eq_right e]; grind) d
  try simp only at h
  rw [h, fsum_single _ a (fun c hc => by rw [ite_eq_right hc]; grind)]; simp

/-- If q' is 0 on the rows through a, there is one such row, and its entry is ±1. -/
theorem Two.col (t : Two s s' q N q' X a₁ a₂ b₀) {a : Fin n} (ha : q a = 0) (h : ∀ d, N d a ≠ 0 → q' d = 0) :
    ∃ d, N d a * N d a = 1 ∧ q' d = 0 ∧ ∀ e, e ≠ d → N e a = 0 := by
  have P := t.m.h.one a; rw [ha] at P
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨d, hd⟩ := fsum_ne (fun d => N d a * N d a) (by grind)
  have hd : N d a ≠ 0 := by intro z; simp only [z] at hd; grind
  have rest : ∀ e, e ≠ d → N e a = 0 := by
    intro e he; apply Classical.byContradiction; intro hz
    have x1 := t.inv ha d; have x2 := t.inv ha e; rw [h d hd] at x1; rw [h e hz] at x2
    have := t.m.h'.disj0 he (h e hz) (h d hd) a
    have : N e a * N d a = 0 := by have t2 := two_ne (α := α); grind
    exact (nzd _ _ this).elim hz hd
  exact ⟨d, by rw [fsum_single _ d (fun e he => by simp only [rest e he]; grind)] at P; grind, h d hd, rest⟩

/-- If q' is not 0 somewhere on the rows through a, row a of the inverse has larger entries than row a' has. -/
theorem Two.big (t : Two s s' q N q' X a₁ a₂ b₀) {a a' d : Fin n} (ha : q a = 0) (ha' : q a' = 0) (e : a ≠ a') (hd : N d a ≠ 0) (hq : q' d ≠ 0) :
    ∃ c, N c a ≠ 0 ∧ X a c ≠ 0 ∧ X a' c ≠ 0 ∧ 4 * (X a' c * X a' c) = q' c * q' c ∧ X a' c * X a' c < X a c * X a c ∧ s a b₀ * (N c a * q' c) < 0 := by
  have g := t.sq ha; have g' := t.sq ha'
  have z : fsum (fun d => s a b₀ * (N d a * q' d)) = 0 := by rw [fsum_mul, t.m.z a, ha]; grind
  obtain ⟨c, hc⟩ := fsum_neg _ z (i := d) (by
    intro k; rcases nzd _ _ k with k | k
    · rw [k] at g; have := OrderedRing.zero_lt_one (R := α); grind
    · exact (nzd _ _ k).elim hd hq)
  have c1 : N c a ≠ 0 := by intro k; simp only [k] at hc; grind
  have c2 : q' c ≠ 0 := by intro k; simp only [k] at hc; grind
  have c3 : N c a' = 0 := (nzd _ _ (t.m.h.disj0 e ha ha' c)).resolve_left c1
  have x := t.inv ha c; have x' := t.inv ha' c; rw [c3] at x'
  have s1 : 4 * (X a' c * X a' c) = q' c * q' c := by
    have : 4 * (X a' c * X a' c) = (2 * X a' c) * (2 * X a' c) := by grind
    rw [this, x']; have : (2 * 0 - s a' b₀ * q' c) * (2 * 0 - s a' b₀ * q' c) = (s a' b₀ * s a' b₀) * (q' c * q' c) := by grind
    rw [this, g']; grind
  have s2 : 4 * (X a c * X a c) = 4 * (N c a * N c a) - 4 * (s a b₀ * (N c a * q' c)) + q' c * q' c := by
    have : 4 * (X a c * X a c) = (2 * X a c) * (2 * X a c) := by grind
    rw [this, x]; have : (2 * N c a - s a b₀ * q' c) * (2 * N c a - s a b₀ * q' c) = 4 * (N c a * N c a) - 4 * (s a b₀ * (N c a * q' c)) + (s a b₀ * s a b₀) * (q' c * q' c) := by grind
    rw [this, g]; grind
  have p1 := sq_nn (N c a); have p2 := sq_nn (X a' c)
  have x2 : X a' c ≠ 0 := by intro k; rw [k] at s1; exact (nzd _ _ (show q' c * q' c = 0 by grind)).elim c2 c2
  have lt : X a' c * X a' c < X a c * X a c := by grind
  exact ⟨c, c1, by intro k; rw [k] at lt; grind, x2, s1, lt, hc⟩

/-- **No pattern II.** q' is 0 on every row that passes through a unit with q_a = 0. -/
theorem Two.clean (t : Two s s' q N q' X a₁ a₂ b₀) {a d : Fin n} (ha : q a = 0) (hd : N d a ≠ 0) : q' d = 0 := by
  apply Classical.byContradiction; intro hq
  have g := t.sq ha
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨a', ea, ha'⟩ := t.other a
  obtain ⟨c, c1, x1, x2, s1, lt, fc⟩ := t.big ha ha' (Ne.symm ea) hd hq
  -- the rows through a' carry no q'
  have cl : ∀ e, N e a' ≠ 0 → q' e = 0 := by
    intro e he; apply Classical.byContradiction; intro hz
    obtain ⟨c', _, y1, y2, _, lt', _⟩ := t.big ha' ha ea he hz
    rw [t.m.h'.size x1 y2, t.m.h'.size x2 y1] at lt; grind
  -- so row a' of the inverse has entries ±1
  obtain ⟨d', u1, u2, _⟩ := t.col ha' cl
  have one : ∀ {e}, X a' e ≠ 0 → X a' e * X a' e = 1 := by
    intro e he
    have x := t.inv ha' d'; rw [u2] at x
    have : X a' d' = N d' a' := by have := two_ne (α := α); have := (nzd 2 (X a' d' - N d' a') (by grind)).resolve_left this; grind
    rw [t.m.h'.size he (show X a' d' ≠ 0 by rw [this]; intro k; rw [k] at u1; grind), this, u1]
  have G := one x2
  -- a term above 0
  have z : fsum (fun d => -(s a b₀ * (N d a * q' d))) = 0 := by
    have : (fun d => -(s a b₀ * (N d a * q' d))) = fun d => -(s a b₀) * (N d a * q' d) := by funext d; grind
    rw [this, fsum_mul, t.m.z a, ha]; grind
  obtain ⟨p, hp⟩ := fsum_neg _ z (i := d) (by
    intro k; rcases nzd (s a b₀) _ (show s a b₀ * (N d a * q' d) = 0 by grind) with k | k
    · rw [k] at g; grind
    · exact (nzd _ _ k).elim hd hq)
  have p1 : N p a ≠ 0 := by intro k; simp only [k] at hp; grind
  have p2 : q' p ≠ 0 := by intro k; simp only [k] at hp; grind
  have p3 : N p a' = 0 := (nzd _ _ (t.m.h.disj0 (Ne.symm ea) ha ha' p)).resolve_left p1
  have x' := t.inv ha' p; rw [p3] at x'
  have g' := t.sq ha'
  have q4 : q' p * q' p = 4 := by
    have hx : X a' p ≠ 0 := by
      intro k; rw [k] at x'
      rcases nzd (s a' b₀) (q' p) (by grind) with k | k
      · rw [k] at g'; grind
      · exact p2 k
    have := one hx
    have e1 : (2 * X a' p) * (2 * X a' p) = 4 := by have : (2 * X a' p) * (2 * X a' p) = 4 * (X a' p * X a' p) := by grind
                                                    rw [this, one hx]; grind
    rw [x'] at e1; have : (2 * 0 - s a' b₀ * q' p) * (2 * 0 - s a' b₀ * q' p) = (s a' b₀ * s a' b₀) * (q' p * q' p) := by grind
    rw [this, g'] at e1; grind
  -- there N_pa² ≥ 1
  have big1 : 1 ≤ N p a * N p a := by
    have x := t.inv ha p
    let m := N p a * N p a
    let f := s a b₀ * (N p a * q' p)
    have fp : 0 < f := by show 0 < s a b₀ * (N p a * q' p); grind
    have ff : f * f = 4 * m := by
      show (s a b₀ * (N p a * q' p)) * (s a b₀ * (N p a * q' p)) = 4 * (N p a * N p a)
      have : (s a b₀ * (N p a * q' p)) * (s a b₀ * (N p a * q' p)) = (s a b₀ * s a b₀) * (q' p * q' p) * (N p a * N p a) := by grind
      rw [this, g, q4]; grind
    have xx : X a p * X a p = m - f + 1 := by
      have : 4 * (X a p * X a p) = 4 * (m - f + 1) := by
        have e : 4 * (X a p * X a p) = (2 * X a p) * (2 * X a p) := by grind
        rw [e, x]; have : (2 * N p a - s a b₀ * q' p) * (2 * N p a - s a b₀ * q' p) = 4 * (N p a * N p a) - 4 * (s a b₀ * (N p a * q' p)) + (s a b₀ * s a b₀) * (q' p * q' p) := by grind
        rw [this, g, q4]; show _ = 4 * (N p a * N p a - s a b₀ * (N p a * q' p) + 1); grind
      have t2 := two_ne (α := α); have := (nzd 2 _ (show 2 * (2 * (X a p * X a p - (m - f + 1))) = 0 by grind)).resolve_left t2
      have := (nzd 2 _ this).resolve_left t2; grind
    show 1 ≤ m
    by_cases hx : X a p = 0
    · rw [hx] at xx
      have : (m - 1) * (m - 1) = 0 := by
        have fe : f = m + 1 := by grind
        rw [fe] at ff; grind
      have := (nzd _ _ this).elim id id; grind
    · rw [t.m.h'.size hx x1] at xx
      have mf : f < m := by grind
      have := OrderedRing.mul_pos (show 0 < m - f by grind) fp
      have := OrderedRing.mul_pos (show 0 < m - f by grind) (show 0 < m by grind)
      have mm : 0 < m * (m - 4) := by grind
      apply Classical.byContradiction; intro k
      have := OrderedRing.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ -(m - 4) by grind)
      grind
  have P := t.m.h.one a; rw [ha] at P
  have pc : p ≠ c := by intro k; rw [k] at hp; grind
  have := fsum_ge2 (fun d => N d a * N d a) (fun d => sq_nn _) pc
  have := sq_nn (N c a)
  have : N c a * N c a ≠ 0 := fun k => (nzd _ _ k).elim c1 c1
  grind

theorem Two.one_col (t : Two s s' q N q' X a₁ a₂ b₀) {a : Fin n} (ha : q a = 0) : ∃ d, N d a * N d a = 1 ∧ q' d = 0 ∧ ∀ e, e ≠ d → N e a = 0 :=
  t.col ha (fun _ hd => t.clean ha hd)
/-- The inverse is in the same case. -/
theorem Two.flip (t : Two s s' q N q' X a₁ a₂ b₀) : ∃ d₁ d₂ e₀, Two s' s q' X q N d₁ d₂ e₀ := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨d₁, u1, v1, _⟩ := t.one_col t.z1
  obtain ⟨d₂, u2, v2, _⟩ := t.one_col t.z2
  have ne : d₁ ≠ d₂ := by
    intro e; rw [← e] at u2
    rcases nzd _ _ (t.m.h.disj0 t.ne t.z1 t.z2 d₁) with k | k
    · rw [k] at u1; grind
    · rw [k] at u2; grind
  have : ∃ e, q' e ≠ 0 := by
    apply Classical.byContradiction; intro no
    have := t.m.z b₀; rw [fsum_zero _ (fun d => by have : q' d = 0 := Classical.not_not.1 (fun k => no ⟨d, k⟩); rw [this]; grind)] at this
    exact t.nb (by grind)
  obtain ⟨e₀, he⟩ := this
  exact ⟨d₁, d₂, e₀, t.m.symm, ne, v1, v2, he⟩
theorem Two.same (t : Two s s' q N q' X a₁ a₂ b₀) {a d : Fin n} (ha : q a = 0) (hd : q' d = 0) : N d a = X a d := by
  have x := t.inv ha d; rw [hd] at x
  have := (nzd 2 (N d a - X a d) (by grind)).resolve_left two_ne; grind
/-- The other real parts of the inverse are ±2. -/
theorem Two.four_sq (t : Two s s' q N q' X a₁ a₂ b₀) {d : Fin n} (hd : q' d ≠ 0) : q' d * q' d = 4 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have g := t.sq t.z1
  have n0 : N d a₁ = 0 := Classical.byContradiction (fun k => hd (t.clean t.z1 k))
  obtain ⟨c, u, v, _⟩ := t.one_col t.z1
  have x := t.inv t.z1 d; rw [n0] at x
  have xc : X a₁ c ≠ 0 := by rw [← t.same t.z1 v]; intro k; rw [k] at u; grind
  have xd : X a₁ d ≠ 0 := by
    intro k; rw [k] at x
    rcases nzd (s a₁ b₀) (q' d) (by grind) with k | k
    · rw [k] at g; grind
    · exact hd k
  have e := t.m.h'.size xd xc; rw [← t.same t.z1 v, u] at e
  have e1 : 4 * (X a₁ d * X a₁ d) = (2 * X a₁ d) * (2 * X a₁ d) := by grind
  rw [x, e] at e1
  have : (2 * 0 - s a₁ b₀ * q' d) * (2 * 0 - s a₁ b₀ * q' d) = (s a₁ b₀ * s a₁ b₀) * (q' d * q' d) := by grind
  rw [this, g] at e1; grind

open Classical in
/-- 1 at 0, else 0: used to count. -/
noncomputable def ind (x : α) : α := if x = 0 then 1 else 0
theorem ind_z {x : α} (h : x = 0) : ind x = 1 := by simp [ind, h]
theorem ind_n {x : α} (h : x ≠ 0) : ind x = 0 := by simp [ind, h]

/-- L and its inverse have equally many units with real part 0. -/
theorem Two.cnt (t : Two s s' q N q' X a₁ a₂ b₀) : fsum (fun a => ind (q a)) = fsum (fun d => ind (q' d)) := by
  have e : ∀ a, ind (q a) = fsum (fun d => ind (q a) * (N d a * N d a)) := fun a => by
    rw [fsum_mul, t.m.h.one a]
    by_cases h : q a = 0
    · rw [ind_z h, h]; grind
    · rw [ind_n h]; grind
  rw [funext e, fsum_swap]; congr 1; funext d
  by_cases hd : q' d = 0
  · obtain ⟨d₁, d₂, e₀, t'⟩ := t.flip
    obtain ⟨a, u, v, w⟩ := t'.one_col hd
    rw [ind_z hd, fsum_single _ a (fun c hc => by
      by_cases h : q c = 0
      · rw [t.same h hd, w c hc]; grind
      · rw [ind_n h]; grind), ind_z v, t.same v hd, u]; grind
  · rw [ind_n hd]; refine fsum_zero _ (fun a => ?_)
    by_cases h : q a = 0
    · have : N d a = 0 := Classical.byContradiction (fun k => hd (t.clean h k))
      rw [this]; grind
    · rw [ind_n h]; grind

/-- On the row of a unit a with q_a = 0:  2 N_da N_db = −σ_a q_b. -/
theorem Two.pair (t : Two s s' q N q' X a₁ a₂ b₀) {a b d : Fin n} (ha : q a = 0) (hd : N d a ≠ 0) (hb : b ≠ a) : 2 * (N d a * N d b) = -(s a b₀ * q b) := by
  obtain ⟨c, _, _, w⟩ := t.one_col ha
  have e : d = c := Classical.byContradiction (fun k => hd (w d k))
  have h := t.m.h.two a b (Ne.symm hb)
  rw [fsum_single _ d (fun x hx => by rw [w x (by rw [← e]; exact hx)]; grind), ha, t.const ha hb] at h; grind
theorem Two.at0 (t : Two s s' q N q' X a₁ a₂ b₀) {d : Fin n} (hd : q' d = 0) : ∃ a, q a = 0 ∧ N d a * N d a = 1 := by
  obtain ⟨d₁, d₂, e₀, t'⟩ := t.flip
  obtain ⟨a, u, v, _⟩ := t'.one_col hd
  exact ⟨a, v, by rw [t.same v hd]; exact u⟩
theorem ne_of_sq {x : α} (h : x * x = 1) : x ≠ 0 := by
  intro k; rw [k] at h; have := OrderedRing.zero_lt_one (R := α); grind
theorem Two.corner (t : Two s s' q N q' X a₁ a₂ b₀) {d b c : Fin n} (hd : q' d = 0) (hb : q b ≠ 0) (hc : q c ≠ 0) : 4 * (N d b * N d c) = q b * q c := by
  obtain ⟨a, v, u⟩ := t.at0 hd
  have h1 := t.pair v (ne_of_sq u) (Ne.symm (ne_of_q v hb)); have h2 := t.pair v (ne_of_sq u) (Ne.symm (ne_of_q v hc))
  have g := t.sq v
  have e : 4 * (N d b * N d c) = (2 * (N d a * N d b)) * (2 * (N d a * N d c)) := by
    have : (2 * (N d a * N d b)) * (2 * (N d a * N d c)) = 4 * ((N d a * N d a) * (N d b * N d c)) := by grind
    rw [this, u]; grind
  rw [e, h1, h2]; have : -(s a b₀ * q b) * -(s a b₀ * q c) = (s a b₀ * s a b₀) * (q b * q c) := by grind
  rw [this, g]; grind
/-- The units with q_b ≠ 0 form an antisymmetric rule, up to flips. -/
theorem Two.anti (t : Two s s' q N q' X a₁ a₂ b₀) {b c : Fin n} (e : b ≠ c) (hb : q b ≠ 0) (hc : q c ≠ 0) : s b c * q c = -(s c b * q b) := by
  obtain ⟨d, u, v, _⟩ := t.one_col t.z1
  have g := t.sq t.z1
  have p1 := t.pair t.z1 (ne_of_sq u) (Ne.symm (ne_of_q t.z1 hb)); have p2 := t.pair t.z1 (ne_of_sq u) (Ne.symm (ne_of_q t.z1 hc))
  have nz : ∀ {x}, q x ≠ 0 → N d x ≠ 0 := by
    intro x hx k; have := t.corner v hx hx; rw [k] at this
    exact (nzd _ _ (show q x * q x = 0 by grind)).elim hx hx
  have r := t.m.h.row d b c e (nz hb) (nz hc)
  have k : s a₁ b₀ * (s b c * q c + s c b * q b) = 0 := by
    have l : s b c * (2 * (N d a₁ * N d c)) = 2 * N d a₁ * (s b c * N d c) := by grind
    have l' : s c b * (2 * (N d a₁ * N d b)) = 2 * N d a₁ * (s c b * N d b) := by grind
    rw [p2, r] at l; rw [p1] at l'; grind
  have := (nzd _ _ k).resolve_left (ne_of_sq g); grind

/-- The rows with q' ≠ 0 only. -/
theorem Two.gram (t : Two s s' q N q' X a₁ a₂ b₀) {b c : Fin n} (hb : q b ≠ 0) (hc : q c ≠ 0) :
    4 * fsum (fun d => (1 - ind (q' d)) * (N d b * N d c)) = (4 - fsum (fun a => ind (q a))) * (q b * q c) + if b = c then 4 else 0 := by
  have e : 4 * fsum (fun d => N d b * N d c) = 4 * fsum (fun d => (1 - ind (q' d)) * (N d b * N d c)) + (q b * q c) * fsum (fun a => ind (q a)) := by
    rw [t.cnt, ← fsum_mul, ← fsum_mul, ← fsum_mul, ← fsum_add]; congr 1; funext d
    by_cases hd : q' d = 0
    · have := t.corner hd hb hc; rw [ind_z hd]; grind
    · rw [ind_n hd]; grind
  by_cases h : b = c
  · subst h; rw [t.m.h.one b] at e; simp only [ite_true]; grind
  · have := t.m.h.two b c h; have := t.anti h hb hc; rw [ite_eq_right h]; grind

/-- **Exactly four** units keep real part 0. -/
theorem Two.count4 (t : Two s s' q N q' X a₁ a₂ b₀) : fsum (fun a => ind (q a)) = 4 := by
  let p := fsum (fun a => ind (q a))
  let Q := fsum (fun a => q a * q a)
  let Q' := fsum (fun d => q' d * q' d)
  let f : Fin n → α := fun d => 4 * ((1 - ind (q' d)) * fsum (fun b => q b * N d b))
  have h : ∀ c, fsum (fun d => f d * N d c) = ((4 - p) * Q + 4) * q c := by
    intro c
    by_cases hc : q c = 0
    · rw [hc, fsum_zero _ (fun d => ?_)]
      · grind
      · by_cases hd : q' d = 0
        · show 4 * ((1 - ind (q' d)) * _) * _ = _; rw [ind_z hd]; grind
        · have : N d c = 0 := Classical.byContradiction (fun k => hd (t.clean hc k))
          rw [this]; grind
    · have e : ∀ d, f d * N d c = fsum (fun b => 4 * q b * ((1 - ind (q' d)) * (N d b * N d c))) := by
        intro d
        have : f d * N d c = (4 * (1 - ind (q' d)) * N d c) * fsum (fun b => q b * N d b) := by show 4 * _ * _ = _; grind
        rw [this, ← fsum_mul]; congr 1; funext b; grind
      rw [funext e, fsum_swap]
      have e' : ∀ b, fsum (fun d => 4 * q b * ((1 - ind (q' d)) * (N d b * N d c))) = ((4 - p) * q c) * (q b * q b) + (if b = c then 4 * q c else 0) := by
        intro b; rw [fsum_mul]
        by_cases hb : q b = 0
        · rw [hb, ite_eq_right (ne_of_q hb hc)]; grind
        · have g := t.gram hb hc
          by_cases h : b = c
          · subst h; simp only [ite_true] at g ⊢; show _ = ((4 - fsum (fun a => ind (q a))) * q b) * (q b * q b) + 4 * q b; grind
          · rw [ite_eq_right h] at g ⊢; show _ = ((4 - fsum (fun a => ind (q a))) * q c) * (q b * q b) + 0; grind
      rw [funext e', fsum_add, fsum_mul, fsum_single (fun b => if b = c then 4 * q c else 0) c (fun x hx => ite_eq_right hx)]
      simp only [ite_true]; show ((4 - p) * q c) * Q + 4 * q c = _; grind
  have D : ∀ d, f d = -((4 - p) * Q + 4) * q' d := by
    intro d; rw [t.m.dual f _ h d]
    have : (fun c => ((4 - p) * Q + 4) * q c * X c d) = fun c => ((4 - p) * Q + 4) * (X c d * q c) := by funext c; grind
    rw [this, fsum_mul, t.m.z' d]; grind
  have s1 : fsum (fun d => q' d * f d) = -((4 - p) * Q + 4) * Q' := by
    show _ = _ * fsum _; rw [← fsum_mul]; congr 1; funext d; rw [D d]; grind
  have s2 : fsum (fun d => q' d * f d) = -4 * Q := by
    have e : ∀ d, q' d * f d = fsum (fun b => 4 * q b * (N d b * q' d)) := by
      intro d
      have : q' d * f d = (4 * q' d) * fsum (fun b => q b * N d b) := by
        show q' d * (4 * ((1 - ind (q' d)) * _)) = _
        by_cases hd : q' d = 0
        · rw [hd]; grind
        · rw [ind_n hd]; grind
      rw [this, ← fsum_mul]; congr 1; funext b; grind
    rw [funext e, fsum_swap]; show _ = -4 * fsum _; rw [← fsum_mul]; congr 1; funext b; rw [fsum_mul, t.m.z b]; grind
  have QQ : Q = Q' := by
    obtain ⟨d₁, d₂, e₀, t'⟩ := t.flip
    have a1 : Q + 4 * p = fsum (fun _ : Fin n => (4 : α)) := by
      show fsum _ + 4 * fsum _ = _; rw [← fsum_mul, ← fsum_add]; congr 1; funext a
      by_cases h : q a = 0
      · rw [ind_z h, h]; grind
      · rw [ind_n h, t'.four_sq h]; grind
    have a2 : Q' + 4 * p = fsum (fun _ : Fin n => (4 : α)) := by
      show fsum _ + 4 * fsum _ = _; rw [t.cnt, ← fsum_mul, ← fsum_add]; congr 1; funext d
      by_cases h : q' d = 0
      · rw [ind_z h, h]; grind
      · rw [ind_n h, t.four_sq h]; grind
    grind
  have Q0 : Q ≠ 0 := fun k => (nzd _ _ (fsum_nn_zero _ (fun a => sq_nn (q a)) k b₀)).elim t.nb t.nb
  rw [s1, ← QQ] at s2
  have k1 := (nzd ((4 - p) * Q) Q (by grind)).resolve_right Q0
  have k2 := (nzd _ _ k1).resolve_right Q0
  show p = 4; grind
theorem Half.unsg (m : Half s s' q N) {a b : Fin n} (e : a ≠ b) {x : α} (h : -(s a b * s b a) * x = 0) : x = 0 := by
  have g := m.sgn a b e; have g' := m.sgn b a (Ne.symm e)
  have : x = -(s a b * s b a) * (-(s a b * s b a) * x) := by
    have : -(s a b * s b a) * (-(s a b * s b a) * x) = (s a b * s a b) * (s b a * s b a) * x := by grind
    rw [this, g, g']; grind
  rw [this, h]; grind

/-- A unit b with q_b ≠ 0: outside the four rows it has one entry N_db, equal to ±1, and it is alone on that row. -/
theorem Two.tail (t : Two s s' q N q' X a₁ a₂ b₀) {b : Fin n} (hb : q b ≠ 0) :
    ∃ d, q' d ≠ 0 ∧ N d b * N d b = 1 ∧ N d b * q' d = -(q b) ∧ (∀ c, c ≠ b → N d c = 0) ∧ (∀ e, q' e ≠ 0 → e ≠ d → N e b = 0) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have two := two_ne (α := α)
  have four : (4 : α) ≠ 0 := by intro k; exact two ((nzd 2 2 (by grind)).elim id id)
  have G : ∀ {c}, q c ≠ 0 → c ≠ b → fsum (fun d => (1 - ind (q' d)) * (N d b * N d c)) = 0 := by
    intro c hc e; have g := t.gram hb hc; rw [t.count4, ite_eq_right (Ne.symm e)] at g
    exact (nzd 4 _ (by grind)).resolve_left four
  have B : fsum (fun d => (1 - ind (q' d)) * (N d b * N d b)) = 1 := by
    have g := t.gram hb hb; rw [t.count4] at g; simp only [ite_true] at g
    have := (nzd 4 (fsum (fun d => (1 - ind (q' d)) * (N d b * N d b)) - 1) (by grind)).resolve_left four; grind
  have alone : ∀ d, q' d ≠ 0 → N d b ≠ 0 → ∀ c, c ≠ b → N d c = 0 := by
    intro d hd hn c hc
    by_cases h : q c = 0
    · exact Classical.byContradiction (fun k => hd (t.clean h k))
    · have z := fsum_nn_zero (fun d => (1 - ind (q' d)) * (-(s b c * s c b) * (N d b * N d c))) (fun d => by
          by_cases k : q' d = 0
          · rw [ind_z k]; grind
          · rw [ind_n k]; have := t.m.h.nn (Ne.symm hc) d; grind) (by
          have : (fun d => (1 - ind (q' d)) * (-(s b c * s c b) * (N d b * N d c))) = fun d => -(s b c * s c b) * ((1 - ind (q' d)) * (N d b * N d c)) := by funext d; grind
          rw [this, fsum_mul, G h hc]; grind) d
      simp only [ind_n hd] at z
      exact (nzd _ _ (t.m.h.unsg (Ne.symm hc) (x := N d b * N d c) (by grind))).resolve_left hn
  obtain ⟨d, hd⟩ := fsum_ne (fun d => (1 - ind (q' d)) * (N d b * N d b)) (by rw [B]; grind)
  have d1 : q' d ≠ 0 := by intro k; simp only [ind_z k] at hd; grind
  have d2 : N d b ≠ 0 := by intro k; simp only [k] at hd; grind
  have uniq : ∀ e, q' e ≠ 0 → e ≠ d → N e b = 0 := by
    intro e he hne; apply Classical.byContradiction; intro hz
    have i1 := t.m.i' d e; have i2 := t.m.i' d d
    rw [fsum_single _ b (fun c hc => by rw [alone e he hz c hc]; grind), ite_eq_right hne] at i1
    rw [fsum_single _ b (fun c hc => by rw [alone d d1 d2 c hc]; grind)] at i2; simp only [ite_true] at i2
    have := (nzd _ _ i1).resolve_right hz; rw [this] at i2; grind
  refine ⟨d, d1, ?_, ?_, alone d d1 d2, uniq⟩
  · rw [fsum_single _ d (fun e he => by
      by_cases k : q' e = 0
      · rw [ind_z k]; grind
      · rw [uniq e k he]; grind), ind_n d1] at B; grind
  · have z := t.m.z b
    rw [fsum_single _ d (fun e he => by
      by_cases k : q' e = 0
      · rw [k]; grind
      · rw [uniq e k he]; grind)] at z; exact z

theorem Two.four_q (t : Two s s' q N q' X a₁ a₂ b₀) {b : Fin n} (hb : q b ≠ 0) : q b * q b = 4 := by
  obtain ⟨_, _, _, t'⟩ := t.flip; exact t'.four_sq hb
/-- The other units meet the four with the sign of q_b. -/
theorem Two.back (t : Two s s' q N q' X a₁ a₂ b₀) {a b : Fin n} (ha : q a = 0) (hb : q b ≠ 0) : s b a * q b = 2 := by
  have e : a ≠ b := ne_of_q ha hb
  have w := t.m.h.two a b e; have g := t.m.h.sgn a b e; have g' := t.m.h.sgn b a (Ne.symm e); have f := t.four_q hb
  have nn := fsum_nn _ (fun d => t.m.h.nn e d); rw [fsum_mul] at nn
  have : 2 * (-(s a b * s b a) * fsum (fun d => N d a * N d b)) = s b a * q b := by
    have : 2 * (-(s a b * s b a) * fsum (fun d => N d a * N d b)) = -(s a b * s b a) * (2 * fsum (fun d => N d a * N d b)) := by grind
    rw [this, w, ha]; have : -(s a b * s b a) * (2 * (0 * q b) - s a b * q b - s b a * 0) = (s a b * s a b) * (s b a * q b) := by grind
    rw [this, g]; grind
  have y : (s b a * q b) * (s b a * q b) = 4 := by
    have : (s b a * q b) * (s b a * q b) = (s b a * s b a) * (q b * q b) := by grind
    rw [this, g', f]; grind
  have := OrderedRing.zero_lt_one (R := α)
  rcases nzd (s b a * q b - 2) (s b a * q b + 2) (by grind) with k | k <;> grind

/-- **The rest is reversed:** for tails d of b and e of c, s'_de = N_db s_bc (and N_db = −1 when q_b = q'_d = 2). -/
theorem Two.rev (t : Two s s' q N q' X a₁ a₂ b₀) {b c d e : Fin n} (hb : q b ≠ 0) (hd : q' d ≠ 0) (nd : N d b * N d b = 1)
    (ub : ∀ x, q' x ≠ 0 → x ≠ d → N x b = 0) (he : q' e ≠ 0) (ne : N e c ≠ 0) (de : e ≠ d) : s' d e = s b c * N d b := by
  have o := t.m.h.out e b c (ub e he de) ne
  obtain ⟨d₁, d₂, e₀, t'⟩ := t.flip
  have T : ∀ x, 2 * ((if x.val = e.val then 0 else s' x e) * N x b) = -(q b) * ind (q' x) + (if x = d then 2 * (s' d e * N d b) else 0) := by
    intro x
    by_cases hx : q' x = 0
    · have xe : x ≠ e := ne_of_q hx he
      rw [ite_eq_right (fun k => xe (Fin.ext k)), ite_eq_right (ne_of_q hx hd), ind_z hx]
      obtain ⟨a, ha, u⟩ := t.at0 hx
      obtain ⟨a', ea, ha'⟩ := t.other a
      obtain ⟨y, v, vy, _⟩ := t.one_col ha'
      obtain ⟨x0, _, _, wa⟩ := t.one_col ha
      have xx0 : x = x0 := Classical.byContradiction (fun k => ne_of_sq u (wa x k))
      have ya : N y a = 0 := (nzd _ _ (t.m.h.disj0 ea ha' ha y)).resolve_left (ne_of_sq v)
      have yx : y ≠ x := by intro k; rw [k] at ya; exact ne_of_sq u ya
      have o' := t.m.h.out y a a' ya (ne_of_sq v)
      rw [fsum_single _ x (fun z hz => by rw [wa z (by rw [← xx0]; exact hz)]; grind), ite_eq_right (fun k => yx (Fin.ext k.symm)), ha,
        t'.const hx yx, t.const ha ea] at o'
      have pr := t.pair ha (ne_of_sq u) (Ne.symm (ne_of_q ha hb)); have g := t.sq ha
      rw [t'.const hx (Ne.symm xe)]
      have : 2 * (s' x e₀ * N x b) = (s' x e₀ * N x a) * (2 * (N x a * N x b)) := by
        have : (s' x e₀ * N x a) * (2 * (N x a * N x b)) = 2 * s' x e₀ * (N x a * N x a) * N x b := by grind
        rw [this, u]; grind
      rw [this, pr, show s' x e₀ * N x a = s a b₀ by grind]
      have : s a b₀ * -(s a b₀ * q b) = -(s a b₀ * s a b₀) * q b := by grind
      rw [this, g]; grind
    · rw [ind_n hx]
      by_cases h : x = d
      · subst h; rw [ite_eq_right (fun k => de (Fin.ext k.symm))]; simp only [ite_true]; grind
      · rw [ub x hx h, ite_eq_right h]; grind
  have S : 2 * fsum (fun x => (if x.val = e.val then 0 else s' x e) * N x b) = -(q b) * 4 + 2 * (s' d e * N d b) := by
    rw [← fsum_mul, funext T, fsum_add, fsum_mul, ← t.cnt, t.count4, fsum_single (fun x => if x = d then 2 * (s' d e * N d b) else 0) d (fun x hx => ite_eq_right hx)]
    simp only [ite_true]
  have k : s' d e * N d b = s b c := by
    have := (nzd 2 (s' d e * N d b - s b c) (by grind)).resolve_left two_ne; grind
  rw [← k]; have : s' d e * N d b * N d b = s' d e * (N d b * N d b) := by grind
  rw [this, nd]; grind
end matrix

section maps
variable {α : Type} [Lean.Grind.Field α] {n : Nat} {s s' : Fin n → Fin n → α} {L M : A α n → A α n}

/-- A linear, onto map from the rule s to the rule s' that keeps squares. -/
structure SqMap (s s' : Fin n → Fin n → α) (L : A α n → A α n) : Prop where
  add : ∀ x y, L (add x y) = add (L x) (L y)
  smul : ∀ c x, L (smul c x) = smul c (L x)
  onto : ∀ y, ∃ x, L x = y
  sq : ∀ x, L (mulC s x x) = mulC s' (L x) (L x)

theorem SqMap.J_eq (H : SqMap s s' L) (x y : A α n) : L (J s x y) = J s' (L x) (L y) := by
  have h := H.sq (AN.add x y)
  rw [mulC_add_left, mulC_add_right, mulC_add_right, H.add, H.add, H.add, H.sq, H.sq, H.add, mulC_add_left, mulC_add_right, mulC_add_right] at h
  unfold J; rw [H.add]
  apply A.ext'
  · have := congrArg A.r h; simp only [AN.add] at this ⊢; grind
  · intro m; have := congrArg (fun z => A.v z m) h; simp only [AN.add] at this ⊢; grind
theorem SqMap.map_one (H : SqMap s s' L) (h2 : (2 : α) ≠ 0) : L one = one := by
  obtain ⟨y, hy⟩ := H.onto one
  have h := H.J_eq y one
  have e : ∀ (r : Fin n → Fin n → α) (z : A α n), J r z one = AN.smul 2 z := fun r z => by
    unfold J; rw [mulC_one_right, mulC_one_left]; exact A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind)
  have e' : ∀ (r : Fin n → Fin n → α) (z : A α n), J r one z = AN.smul 2 z := fun r z => by
    unfold J; rw [mulC_one_right, mulC_one_left]; exact A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind)
  rw [e, H.smul, hy, e'] at h
  apply A.ext'
  · have := congrArg A.r h; simp only [AN.smul] at this; grind
  · intro m; have := congrArg (fun z => A.v z m) h; simp only [AN.smul] at this; grind
theorem SqMap.r1 (H : SqMap s s' L) (h2 : (2 : α) ≠ 0) (a : Fin n) :
    (L (eU a)).r * (L (eU a)).r - fsum (fun d => (L (eU a)).v d * (L (eU a)).v d) = -1 := by
  have h := congrArg A.r (H.sq (eU a)); rw [sq_unit, H.smul, H.map_one h2] at h
  simp only [mulC, AN.smul, one] at h; grind
theorem SqMap.v1 (H : SqMap s s' L) (h2 : (2 : α) ≠ 0) (a d : Fin n) :
    (L (eU a)).v d * (2 * (L (eU a)).r + cross s' (L (eU a)) d) = 0 := by
  have h := congrArg (fun z => A.v z d) (H.sq (eU a)); rw [sq_unit, H.smul, H.map_one h2] at h
  simp only [mulC, AN.smul, one] at h; grind
theorem SqMap.r2 (H : SqMap s s' L) {a b : Fin n} (e : a ≠ b) :
    2 * ((L (eU a)).r * (L (eU b)).r) - 2 * fsum (fun d => (L (eU a)).v d * (L (eU b)).v d) = s a b * (L (eU b)).r + s b a * (L (eU a)).r := by
  have h := congrArg A.r (H.J_eq (eU a) (eU b)); rw [J_units a b e, H.add, H.smul, H.smul] at h
  have c : fsum (fun d => (L (eU b)).v d * (L (eU a)).v d) = fsum (fun d => (L (eU a)).v d * (L (eU b)).v d) := by congr 1; funext d; grind
  simp only [J, mulC, AN.add, AN.smul, c] at h; grind
theorem SqMap.v2 (H : SqMap s s' L) {a b : Fin n} (e : a ≠ b) (d : Fin n) :
    (2 * (L (eU a)).r + cross s' (L (eU a)) d) * (L (eU b)).v d + (2 * (L (eU b)).r + cross s' (L (eU b)) d) * (L (eU a)).v d
      = s a b * (L (eU b)).v d + s b a * (L (eU a)).v d := by
  have h := congrArg (fun z => A.v z d) (H.J_eq (eU a) (eU b)); rw [J_units a b e, H.add, H.smul, H.smul] at h
  simp only [J, mulC, AN.add, AN.smul] at h; grind

theorem SqMap.half (H : SqMap s s' L) (h2 : (2 : α) ≠ 0) (hs : ∀ a b, a ≠ b → s a b * s a b = 1) :
    Half s s' (fun a => (L (eU a)).r) (fun d a => (L (eU a)).v d) where
  sgn := hs
  one a := by have := H.r1 h2 a; grind
  two a b e := by have := H.r2 e; grind
  row d a b e ha hb := by
    have p := (nzd _ _ (H.v1 h2 a d)).resolve_left ha; have p' := (nzd _ _ (H.v1 h2 b d)).resolve_left hb
    have := H.v2 e d; rw [p, p'] at this; grind
  out d a b ha hb := by
    have e : a ≠ b := by intro k; rw [k] at ha; exact hb ha
    have p' := (nzd _ _ (H.v1 h2 b d)).resolve_left hb
    have := H.v2 e d; rw [p', ha] at this
    have := (nzd _ _ (show (2 * (L (eU a)).r + cross s' (L (eU a)) d - s a b) * (L (eU b)).v d = 0 by grind)).resolve_right hb
    unfold cross at this; grind

/-- A linear map with L(1) = 1, written out from its values on the units. -/
theorem expand (ha : ∀ x y, L (add x y) = add (L x) (L y)) (hs : ∀ c x, L (smul c x) = smul c (L x)) (h1 : L one = one) (y : A α n) :
    L y = ⟨y.r + fsum (fun d => y.v d * (L (eU d)).r), fun m => fsum (fun d => y.v d * (L (eU d)).v m)⟩ := by
  refine eq_on_units (M := fun y => ⟨y.r + fsum (fun d => y.v d * (L (eU d)).r), fun m => fsum (fun d => y.v d * (L (eU d)).v m)⟩) ha hs ?_ ?_ ?_ ?_ y
  · intro x y; apply A.ext'
    · simp only [AN.add]; have : (fun d => (x.v d + y.v d) * (L (eU d)).r) = fun d => x.v d * (L (eU d)).r + y.v d * (L (eU d)).r := by funext d; grind
      rw [this, fsum_add]; grind
    · intro m; simp only [AN.add]; rw [← fsum_add]; congr 1; funext d; grind
  · intro c x; apply A.ext'
    · simp only [AN.smul]; have : (fun d => c * x.v d * (L (eU d)).r) = fun d => c * (x.v d * (L (eU d)).r) := by funext d; grind
      rw [this, fsum_mul]; grind
    · intro m; simp only [AN.smul]; rw [← fsum_mul]; congr 1; funext d; grind
  · rw [h1]; apply A.ext'
    · simp only [one]; rw [fsum_zero _ (fun d => by grind)]; grind
    · intro m; simp only [one]; rw [fsum_zero _ (fun d => by grind)]
  · intro b; apply A.ext'
    · simp only; rw [fsum_single _ b (fun d hd => by simp only [eU, dlS, ite_eq_right hd]; grind)]; simp [eU, dlS]; try grind
    · intro m; simp only; rw [fsum_single _ b (fun d hd => by simp only [eU, dlS, ite_eq_right hd]; grind)]; simp [eU, dlS]; try grind

theorem SqMap.mat (H : SqMap s s' L) (K : SqMap s' s M) (h2 : (2 : α) ≠ 0) (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1)
    (ml : ∀ x, M (L x) = x) (lm : ∀ y, L (M y) = y) :
    Mat s s' (fun a => (L (eU a)).r) (fun d a => (L (eU a)).v d) (fun d => (M (eU d)).r) (fun a d => (M (eU d)).v a) where
  h := H.half h2 hs
  h' := K.half h2 hs'
  z a := by have := congrArg A.r (ml (eU a)); rw [expand K.add K.smul (K.map_one h2)] at this; simp only [eU] at this ⊢; grind
  z' d := by have := congrArg A.r (lm (eU d)); rw [expand H.add H.smul (H.map_one h2)] at this; simp only [eU] at this ⊢; grind
  i a c := by have := congrArg (fun z => A.v z c) (ml (eU a)); rw [expand K.add K.smul (K.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this
  i' d e := by have := congrArg (fun z => A.v z e) (lm (eU d)); rw [expand H.add H.smul (H.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this
end maps

section inverse
variable {α : Type} [Lean.Grind.Field α] {n : Nat} {s s' : Fin n → Fin n → α} {L : A α n → A α n}

/-- Fewer equations than unknowns over a field (int_solution of AnySigns.lean does it over ℤ). -/
theorem field_solution (m : Nat) : ∀ (k : Nat) (R : Nat → Nat → α), k < m →
    ∃ y : Nat → α, (∃ j, j < m ∧ y j ≠ 0) ∧ ∀ i, i < k → rsum (fun j => R i j * y j) m = 0 := by
  by_cases one0 : (1 : α) = 0
  · exact fun _ _ _ => absurd one0 (Lean.Grind.Field.zero_ne_one (α := α)).symm
  induction m with
  | zero => intro k R h; omega
  | succ m ih =>
    intro k R hk
    by_cases hall : ∀ i, i < k → R i m = 0
    · refine ⟨fun j => if j = m then 1 else 0, ⟨m, by omega, by simp [one0]⟩, fun i hi => ?_⟩
      apply rsum_zero; intro j hj
      by_cases e : j = m
      · subst e; rw [hall i hi]; grind
      · show R i j * (if j = m then 1 else 0) = 0; rw [ite_eq_right e]; grind
    · have ⟨q, hq, hp⟩ : ∃ q, q < k ∧ R q m ≠ 0 := by
        apply Classical.byContradiction; intro h; apply hall; intro i hi
        exact Classical.byContradiction fun h' => h ⟨i, hi, h'⟩
      obtain ⟨y, ⟨j0, hj0, hy0⟩, hy⟩ := ih (k - 1)
        (fun i j => R q m * R (if i = q then k - 1 else i) j - R (if i = q then k - 1 else i) m * R q j) (by omega)
      refine ⟨fun j => if j < m then R q m * y j else - rsum (fun j => R q j * y j) m,
        ⟨j0, by omega, by simp only [hj0, ite_true]; exact fun h => (nzd _ _ h).elim hp hy0⟩, fun i hi => ?_⟩
      have e1 : rsum (fun j => R i j * (if j < m then R q m * y j else - rsum (fun j => R q j * y j) m)) m
          = R q m * rsum (fun j => R i j * y j) m := by
        have := rsum_lin (R q m) 0 (fun j => R i j * y j) (fun _ => 0) m
        rw [show R q m * rsum (fun j => R i j * y j) m = rsum (fun j => R q m * (R i j * y j) + 0 * 0) m by rw [this]; grind]
        apply rsum_congr; intro j hj; simp only [hj, ite_true]; grind
      simp only [rsum]; rw [e1]; simp only [Nat.lt_irrefl, ite_false]
      by_cases e : i = q
      · subst e; grind
      · have red : ∀ i', i' < k - 1 → (if i' = q then k - 1 else i') = i →
            R q m * rsum (fun j => R i j * y j) m - R i m * rsum (fun j => R q j * y j) m = 0 := by
          intro i' h1 h2
          have := hy i' h1
          simp only [h2] at this
          rw [← this]
          have l := rsum_lin (R q m) (- R i m) (fun j => R i j * y j) (fun j => R q j * y j) m
          rw [show rsum (fun j => (R q m * R i j - R i m * R q j) * y j) m
            = rsum (fun j => R q m * (R i j * y j) + - R i m * (R q j * y j)) m by
              apply rsum_congr; intro j _; grind]
          rw [l]; grind
        have : R q m * rsum (fun j => R i j * y j) m - R i m * rsum (fun j => R q j * y j) m = 0 := by
          by_cases h : i = k - 1
          · exact red q (by omega) (by simp [h])
          · exact red i (by omega) (by simp [e])
        grind

/-- A linear onto map that keeps squares has an inverse of the same kind. -/
theorem SqMap.inverse (H : SqMap s s' L) (h2 : (2 : α) ≠ 0) : ∃ M, SqMap s' s M ∧ (∀ x, M (L x) = x) ∧ ∀ y, L (M y) = y := by
  let Y : Fin n → A α n := fun d => Classical.choose (H.onto (eU d))
  have hY : ∀ d, L (Y d) = eU d := fun d => Classical.choose_spec (H.onto (eU d))
  let M : A α n → A α n := fun y => ⟨y.r + fsum (fun d => y.v d * (Y d).r), fun m => fsum (fun d => y.v d * (Y d).v m)⟩
  have Ma : ∀ x y, M (AN.add x y) = AN.add (M x) (M y) := fun x y => by
    apply A.ext'
    · simp only [M, AN.add]; have : (fun d => (x.v d + y.v d) * (Y d).r) = fun d => x.v d * (Y d).r + y.v d * (Y d).r := by funext d; grind
      rw [this, fsum_add]; grind
    · intro m; simp only [M, AN.add]; rw [← fsum_add]; congr 1; funext d; grind
  have Ms : ∀ c x, M (AN.smul c x) = AN.smul c (M x) := fun c x => by
    apply A.ext'
    · simp only [M, AN.smul]; have : (fun d => c * x.v d * (Y d).r) = fun d => c * (x.v d * (Y d).r) := by funext d; grind
      rw [this, fsum_mul]; grind
    · intro m; simp only [M, AN.smul]; rw [← fsum_mul]; congr 1; funext d; grind
  have M1 : M one = one := by
    apply A.ext'
    · simp only [M, one]; rw [fsum_zero _ (fun d => by grind)]; grind
    · intro m; simp only [M, one]; exact fsum_zero _ (fun d => by grind)
  have Mu : ∀ b, M (eU b) = Y b := fun b => by
    apply A.ext'
    · simp only [M]; rw [fsum_single _ b (fun d hd => by simp only [eU, dlS, ite_eq_right hd]; grind)]; simp [eU, dlS]; try grind
    · intro m; simp only [M]; rw [fsum_single _ b (fun d hd => by simp only [eU, dlS, ite_eq_right hd]; grind)]; simp [eU, dlS]; try grind
  have LM : ∀ y, L (M y) = y := fun y =>
    eq_on_units (L := fun y => L (M y)) (M := fun y => y) (fun x y => by rw [Ma, H.add]) (fun c x => by rw [Ms, H.smul]) (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [M1, H.map_one h2]) (fun b => by rw [Mu, hY]) y
  -- n + 2 vectors (the Y_d, 1 and x) in n + 1 coordinates are dependent, so x is a value of M
  have ML : ∀ x, M (L x) = x := by
    intro x
    let co : A α n → Nat → α := fun z i => if h : i < n then z.v ⟨i, h⟩ else z.r
    let ve : Nat → A α n := fun j => if h : j < n then Y ⟨j, h⟩ else if j = n then one else x
    obtain ⟨y, ⟨j0, hj0, hy0⟩, hy⟩ := field_solution (n + 2) (n + 1) (fun i j => co (ve j) i) (by omega)
    let w : A α n := ⟨y n, fun d => y d.val⟩
    have vn : ve n = one := by simp [ve]
    have vx : ve (n + 1) = x := by
      show (if h : n + 1 < n then Y ⟨n + 1, h⟩ else if n + 1 = n then one else x) = x
      rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    have vd : ∀ d : Fin n, ve d.val = Y d := fun d => by simp [ve, d.isLt]
    have eq : ∀ i, i < n + 1 → fsum (fun d : Fin n => co (Y d) i * y d.val) + co one i * y n + co x i * y (n + 1) = 0 := by
      intro i hi; have := hy i hi; simp only [rsum] at this
      rw [vn, vx, ← fsum_rsum] at this; simp only [vd] at this; exact this
    have z : AN.add (M w) (AN.smul (y (n + 1)) x) = ⟨0, fun _ => 0⟩ := by
      apply A.ext'
      · have := eq n (by omega); simp only [co, Nat.lt_irrefl, dite_false, one] at this
        simp only [M, AN.add, AN.smul, w]
        have c : (fun d : Fin n => (Y d).r * y d.val) = fun d => y d.val * (Y d).r := by funext d; grind
        rw [c] at this; grind
      · intro m; have := eq m.val (by omega); simp only [co, m.isLt, dite_true, one, Fin.eta] at this
        simp only [M, AN.add, AN.smul, w]
        have c : (fun d : Fin n => (Y d).v m * y d.val) = fun d => y d.val * (Y d).v m := by funext d; grind
        rw [c] at this; grind
    have L0 : L ⟨0, fun _ => 0⟩ = ⟨0, fun _ => 0⟩ := by
      have := H.smul 0 AN.one
      have e : AN.smul 0 (one : A α n) = ⟨0, fun _ => 0⟩ := A.ext' (by simp only [AN.smul]; grind) (fun m => by simp only [AN.smul]; grind)
      rw [e] at this; rw [this]; exact A.ext' (by simp only [AN.smul]; grind) (fun m => by simp only [AN.smul]; grind)
    have k0 : y (n + 1) ≠ 0 := by
      intro k; rw [k] at z
      have : M w = ⟨0, fun _ => 0⟩ := by
        rw [← z]; exact A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind)
      have hw : w = ⟨0, fun _ => 0⟩ := by rw [← LM w, this, L0]
      apply hy0
      by_cases a : j0 < n
      · have := congrArg (fun z => A.v z ⟨j0, a⟩) hw; exact this
      · by_cases b : j0 = n
        · rw [b]; exact congrArg A.r hw
        · rw [show j0 = n + 1 by omega]; exact k
    let u : A α n := AN.smul (-(y (n + 1))⁻¹) w
    have xu : M u = x := by
      show M (AN.smul _ w) = x; rw [Ms]
      have i1 : (y (n + 1))⁻¹ * y (n + 1) = 1 := by grind
      apply A.ext'
      · have := congrArg A.r z; simp only [AN.add, AN.smul] at this ⊢
        have : (M w).r = -(y (n + 1) * x.r) := by grind
        rw [this]; have : -(y (n + 1))⁻¹ * -(y (n + 1) * x.r) = ((y (n + 1))⁻¹ * y (n + 1)) * x.r := by grind
        rw [this, i1]; grind
      · intro m; have := congrArg (fun z => A.v z m) z; simp only [AN.add, AN.smul] at this ⊢
        have : (M w).v m = -(y (n + 1) * x.v m) := by grind
        rw [this]; have : -(y (n + 1))⁻¹ * -(y (n + 1) * x.v m) = ((y (n + 1))⁻¹ * y (n + 1)) * x.v m := by grind
        rw [this, i1]; grind
    rw [← xu, LM]
  exact ⟨M, ⟨Ma, Ms, fun x => ⟨L x, ML x⟩, fun y => by rw [← ML (mulC s (M y) (M y)), H.sq, LM]⟩, ML, LM⟩
end inverse

section final
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {s s' : Fin n → Fin n → α} {L : A α n → A α n}
open Lean.Grind

/-- **Two units keep real part 0, one does not.** Write r_a = Re L(e_a). Then exactly four units have r_a = 0; they have one sign towards every other unit; and L is known. -/
theorem two_zeros (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) (H : SqMap s s' L)
    {a₁ a₂ b₀ : Fin n} (ne : a₁ ≠ a₂) (z1 : (L (eU a₁)).r = 0) (z2 : (L (eU a₂)).r = 0) (nb : (L (eU b₀)).r ≠ 0) :
    -- the rule: four units K …
    fsum (fun a => ind (L (eU a)).r) = 4 ∧
    (∀ a c, (L (eU a)).r = 0 → c ≠ a → s a c = s a b₀) ∧
    (∀ a b, (L (eU a)).r = 0 → (L (eU b)).r ≠ 0 → s b a * (L (eU b)).r = 2) ∧
    -- … and an antisymmetric rest, up to flips
    (∀ b c, b ≠ c → (L (eU b)).r ≠ 0 → (L (eU c)).r ≠ 0 → s b c * (L (eU c)).r = -(s c b * (L (eU b)).r)) ∧
    -- the map: a renumbering π and signs ε
    ∃ (π : Fin n → Fin n) (ε : Fin n → α), (∀ a, ε a * ε a = 1) ∧ (∀ a b, π a = π b → a = b) ∧
      (∀ a, (L (eU a)).r = 0 → L (eU a) = smul (ε a) (eU (π a))) ∧
      (∀ b, (L (eU b)).r ≠ 0 → (L (eU b)).r * (L (eU b)).r = 4 ∧
        L (eU b) = add (smul (L (eU b)).r (add one (smul (-hf) ⟨0, fun m => fsum (fun a => ind (L (eU a)).r * (s a b₀ * (L (eU a)).v m))⟩))) (smul (ε b) (eU (π b)))) ∧
      -- on the rest π reverses the rule
      (∀ b c, b ≠ c → (L (eU b)).r ≠ 0 → (L (eU c)).r ≠ 0 → s' (π b) (π c) = s b c * ε b) := by
  have h2 := two_ne (α := α)
  obtain ⟨M, K, ml, lm⟩ := H.inverse h2
  have t : Two s s' (fun a => (L (eU a)).r) (fun d a => (L (eU a)).v d) (fun d => (M (eU d)).r) (fun a d => (M (eU d)).v a) a₁ a₂ b₀ :=
    ⟨H.mat K h2 hs hs' ml lm, ne, z1, z2, nb⟩
  refine ⟨t.count4, fun a c ha e => t.const (a := a) ha e, fun a b ha hb => t.back (a := a) (b := b) ha hb, fun b c e hb hc => t.anti e hb hc, ?_⟩
  have ch : ∀ a, ∃ d, (L (eU a)).v d * (L (eU a)).v d = 1 ∧ ((L (eU a)).r = 0 → (M (eU d)).r = 0 ∧ ∀ e, e ≠ d → (L (eU a)).v e = 0) ∧
      ((L (eU a)).r ≠ 0 → (M (eU d)).r ≠ 0 ∧ (∀ c, c ≠ a → (L (eU c)).v d = 0) ∧ ∀ e, (M (eU e)).r ≠ 0 → e ≠ d → (L (eU a)).v e = 0) := by
    intro a
    by_cases h : (L (eU a)).r = 0
    · obtain ⟨d, u, v, w⟩ := t.one_col (a := a) h; exact ⟨d, u, fun _ => ⟨v, w⟩, fun k => absurd h k⟩
    · obtain ⟨d, v, u, _, w, x⟩ := t.tail (b := a) h; exact ⟨d, u, fun k => absurd k h, fun _ => ⟨v, w, x⟩⟩
  let π : Fin n → Fin n := fun a => Classical.choose (ch a)
  have hp : ∀ a, _ := fun a => Classical.choose_spec (ch a)
  refine ⟨π, fun a => (L (eU a)).v (π a), fun a => (hp a).1, ?_, ?_, ?_, ?_⟩
  · intro a b e
    have ua := (hp a).1; have ub := (hp b).1
    apply Classical.byContradiction; intro nab
    have e' : Classical.choose (ch a) = Classical.choose (ch b) := e
    by_cases ha : (L (eU a)).r = 0 <;> by_cases hb : (L (eU b)).r = 0
    · have := t.m.h.disj0 nab ha hb (π a)
      rcases nzd _ _ this with k | k
      · exact ne_of_sq ua k
      · rw [e] at k; exact ne_of_sq ub k
    · have := ((hp a).2.1 ha).1; have k := ((hp b).2.2 hb).1; rw [← e'] at k; exact k this
    · have := ((hp b).2.1 hb).1; have k := ((hp a).2.2 ha).1; rw [e'] at k; exact k this
    · have := ((hp b).2.2 hb).2.1 a nab; rw [← e'] at this; exact ne_of_sq ua this
  · intro a ha
    apply A.ext'
    · simp only [AN.smul, eU]; have : (L (eU a)).r = 0 := ha; unfold eU at this; rw [this]; grind
    · intro m; simp only [AN.smul]
      by_cases h : m = π a
      · rw [h]; simp [eU, dlS]; try grind
      · have := ((hp a).2.1 ha).2 m h; rw [this]; simp only [eU, dlS, ite_eq_right h]; grind
  · intro b hb
    refine ⟨t.four_q (b := b) hb, ?_⟩
    have hh := hf_eq h2
    apply A.ext'
    · simp only [AN.smul, AN.add, one]; rw [show (eU (π b) : A α n).r = 0 from rfl]; grind
    · intro m; simp only [AN.smul, AN.add, one]
      by_cases hm : (M (eU m)).r = 0
      · obtain ⟨a, ha, u⟩ := t.at0 (d := m) hm
        have ha : (L (eU a)).r = 0 := ha
        have u : (L (eU a)).v m * (L (eU a)).v m = 1 := u
        have nm : m ≠ π b := by intro k; exact ((hp b).2.2 hb).1 (by show (M (eU (π b))).r = 0; rw [← k]; exact hm)
        have pr : 2 * ((L (eU a)).v m * (L (eU b)).v m) = -(s a b₀ * (L (eU b)).r) := t.pair (a := a) (b := b) ha (ne_of_sq u) (Ne.symm (ne_of_q (q := fun a => (L (eU a)).r) ha hb))
        rw [fsum_single _ a (fun c hc => by
          by_cases h : (L (eU c)).r = 0
          · have : (L (eU c)).v m = 0 := (nzd _ _ (t.m.h.disj0 hc h ha m)).resolve_right (ne_of_sq u)
            rw [this]; grind
          · rw [ind_n h]; grind), ind_z ha, show (eU (π b) : A α n).v m = 0 from ite_eq_right nm]
        have : (L (eU b)).v m = hf * (L (eU a)).v m * (2 * ((L (eU a)).v m * (L (eU b)).v m)) := by
          have : hf * (L (eU a)).v m * (2 * ((L (eU a)).v m * (L (eU b)).v m)) = (2 * hf) * ((L (eU a)).v m * (L (eU a)).v m) * (L (eU b)).v m := by grind
          rw [this, hh, u]; grind
        rw [this, pr]; grind
      · rw [fsum_zero _ (fun a => by
          by_cases h : (L (eU a)).r = 0
          · have : (L (eU a)).v m = 0 := Classical.byContradiction (fun k => hm (t.clean (a := a) h k))
            rw [this]; grind
          · rw [ind_n h]; grind)]
        by_cases h : m = π b
        · rw [h]; simp [eU, dlS]; try grind
        · rw [((hp b).2.2 hb).2.2 m hm h]; simp only [eU, dlS, ite_eq_right h]; grind
  · intro b c e hb hc
    have w := (hp b).2.2 hb; have w' := (hp c).2.2 hc
    refine t.rev (b := b) (c := c) (d := π b) (e := π c) hb w.1 (hp b).1 w.2.2 w'.1 (ne_of_sq (hp c).1) ?_
    intro k
    have := w.2.1 c (Ne.symm e); have k' : Classical.choose (ch c) = Classical.choose (ch b) := k
    rw [← k'] at this; exact ne_of_sq (hp c).1 this

/-- **Every real part 0:** then L is a signed renumbering of the units, and it keeps products. -/
theorem all_zero (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) (H : SqMap s s' L) (z : ∀ a, (L (eU a)).r = 0) :
    (∃ (π : Fin n → Fin n) (ε : Fin n → α), (∀ a, ε a * ε a = 1) ∧ (∀ a b, π a = π b → a = b) ∧ (∀ a, L (eU a) = smul (ε a) (eU (π a))) ∧
      ∀ a b, a ≠ b → s' (π a) (π b) = ε a * s a b) ∧
    ∀ x y, L (mulC s x y) = mulC s' (L x) (L y) := by
  have h2 := two_ne (α := α)
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨M, K, ml, lm⟩ := H.inverse h2
  have m := H.mat K h2 hs hs' ml lm
  have dj : ∀ {a b : Fin n}, a ≠ b → ∀ d, (L (eU a)).v d * (L (eU b)).v d = 0 := fun e d => m.h.disj0 e (z _) (z _) d
  have ch : ∀ a, ∃ d, (L (eU a)).v d * (L (eU a)).v d = 1 ∧ (∀ e, e ≠ d → (L (eU a)).v e = 0) := by
    intro a
    have P : fsum (fun d => (L (eU a)).v d * (L (eU a)).v d) = 1 := by have := m.h.one a; simp only [z a] at this; grind
    obtain ⟨d, hd⟩ := fsum_ne (fun d => (L (eU a)).v d * (L (eU a)).v d) (by rw [P]; grind)
    have hd : (L (eU a)).v d ≠ 0 := by intro k; simp only [k] at hd; grind
    have uniq : ∀ e, e ≠ d → (L (eU a)).v e = 0 := by
      intro e he; apply Classical.byContradiction; intro hz
      have i1 := m.i' d e; have i2 := m.i' d d; simp only at i1 i2
      rw [fsum_single _ a (fun c hc => by rw [(nzd _ _ (dj hc e)).resolve_right hz]; grind), ite_eq_right he] at i1
      rw [fsum_single _ a (fun c hc => by rw [(nzd _ _ (dj hc d)).resolve_right hd]; grind)] at i2; simp only [ite_true] at i2
      have := (nzd _ _ i1).resolve_right hz; rw [this] at i2; grind
    exact ⟨d, by rw [fsum_single _ d (fun e he => by rw [uniq e he]; grind)] at P; exact P, uniq⟩
  let π : Fin n → Fin n := fun a => Classical.choose (ch a)
  have hp : ∀ a, (L (eU a)).v (π a) * (L (eU a)).v (π a) = 1 ∧ (∀ e, e ≠ π a → (L (eU a)).v e = 0) := fun a => Classical.choose_spec (ch a)
  have inj : ∀ a b, π a = π b → a = b := by
    intro a b e; apply Classical.byContradiction; intro nab
    rcases nzd _ _ (dj nab (π a)) with k | k
    · exact ne_of_sq (hp a).1 k
    · rw [e] at k; exact ne_of_sq (hp b).1 k
  have im : ∀ a, L (eU a) = smul ((L (eU a)).v (π a)) (eU (π a)) := by
    intro a; apply A.ext'
    · simp only [AN.smul, eU]; have := z a; unfold eU at this; rw [this]; grind
    · intro k; simp only [AN.smul]
      by_cases h : k = π a
      · rw [h]; simp [eU, dlS]; try grind
      · rw [(hp a).2 k h]; simp only [eU, dlS, ite_eq_right h]; grind
  have rule : ∀ a b, a ≠ b → s' (π a) (π b) = (L (eU a)).v (π a) * s a b := by
    intro a b e
    have pab : π b ≠ π a := fun k => e (inj a b k.symm)
    have o := m.h.out (π b) a b ((hp a).2 _ pab) (ne_of_sq (hp b).1)
    simp only [z a] at o
    rw [fsum_single _ (π a) (fun c hc => by rw [(hp a).2 c hc]; grind), ite_eq_right (fun k => pab (Fin.ext k.symm))] at o
    have u := (hp a).1
    have : s' (π a) (π b) = ((L (eU a)).v (π a) * (L (eU a)).v (π a)) * s' (π a) (π b) := by rw [u]; grind
    rw [this, ← o]; grind
  refine ⟨⟨π, fun a => (L (eU a)).v (π a), fun a => (hp a).1, inj, im, rule⟩, ?_⟩
  -- products of units, then all products
  have hab : ∀ a b, L (mulC s (eU a) (eU b)) = mulC s' (L (eU a)) (L (eU b)) := by
    intro a b
    by_cases e : a = b
    · rw [e]; exact H.sq _
    · have ev : a.val ≠ b.val := fun q => e (Fin.ext q)
      have pab : (π a).val ≠ (π b).val := fun q => e (inj a b (Fin.ext q))
      have l : mulC s (eU a) (eU b) = AN.smul (s a b) (eU b) := by
        rw [mulC_eU, cross_eU, ite_eq_right ev]; apply A.ext'
        · simp only [AN.smul, pl, AN.add, one, eU, dlS, ite_eq_right (Ne.symm e)]; grind
        · intro k; simp only [AN.smul, pl, AN.add, one, eU, dlS, ite_eq_right (Ne.symm e)]; grind
      have l' : mulC s' (eU (π a)) (eU (π b)) = AN.smul (s' (π a) (π b)) (eU (π b)) := by
        rw [mulC_eU, cross_eU, ite_eq_right pab]; have q : π b ≠ π a := fun k => pab (by rw [k])
        apply A.ext'
        · simp only [AN.smul, pl, AN.add, one, eU, dlS, ite_eq_right q]; grind
        · intro k; simp only [AN.smul, pl, AN.add, one, eU, dlS, ite_eq_right q]; grind
      have u := (hp a).1
      rw [l, H.smul, im b, im a, mulC_smul_left, mulC_smul_right, l', rule a b e]
      apply A.ext'
      · simp only [AN.smul, eU]; grind
      · intro k; simp only [AN.smul]; grind
  have step : ∀ a y, L (mulC s (eU a) y) = mulC s' (L (eU a)) (L y) := fun a y =>
    eq_on_units (L := fun y => L (mulC s (eU a) y)) (M := fun y => mulC s' (L (eU a)) (L y))
      (fun x y => by rw [mulC_add_right, H.add]) (fun c x => by rw [mulC_smul_right, H.smul]) (fun x y => by rw [H.add, mulC_add_right])
      (fun c x => by rw [H.smul, mulC_smul_right]) (by rw [mulC_one_right, H.map_one h2, mulC_one_right]) (hab a) y
  intro x y
  exact eq_on_units (L := fun x => L (mulC s x y)) (M := fun x => mulC s' (L x) (L y))
      (fun x z => by rw [mulC_add_left, H.add]) (fun c x => by rw [mulC_smul_left, H.smul]) (fun x z => by rw [H.add, mulC_add_left])
      (fun c x => by rw [H.smul, mulC_smul_left]) (by rw [mulC_one_left, H.map_one h2, mulC_one_left]) (fun a => step a y) x
end final
end AN

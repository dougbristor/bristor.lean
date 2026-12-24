-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# Two structure facts at every rank: the hand dial is rigid, and no value collapses on both sides (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after SquareSym.lean.

  * `hand_dial`     mix t x y = (1 − t)·xy + t·yx is the product at t = 0 and its opposite at t = 1, and has the same squares at every t.
                    An isomorphism from the algebra at s to the algebra at t exists only for s = t (n ≥ 2): every setting is a new algebra
  * `right_small`   at rank n ≥ 3, if x ↦ xv has rank ≤ 2 and v ≠ 0, then v = t·e_k or v = t·(e_k + e_{k+1})
  * `left_big`      and for those v the map x ↦ vx has rank ≥ 3
  * `one_side`      so no v ≠ 0 has rank ≤ 2 on both sides

"Rank ≤ 2" is said without dimensions: no three images are independent (`Thin`). The first statement is Theorem A applied once.
The last was known for n = 3 … 7 by Gröbner bases (2 September 2026); those also give the equality of ideals, which is not proved here.
`right_small` and `one_side` need an ordered field (a² + b² = 0 only for a = b = 0). At rank 2 `one_side` is false: e₁ + e₂.
-/

namespace AN
section dial
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- The dial between the product (t = 0) and its opposite (t = 1). -/
def mix (t : α) (x y : A α n) : A α n := add (smul (1 - t) (mul x y)) (smul t (mul y x))

theorem mix_sq (t : α) (x : A α n) : mix t x x = mul x x := by
  apply A.ext'
  · simp only [mix, add, smul]; grind
  · intro m; simp only [mix, add, smul]; grind

theorem sigma_mix (t : α) (x y : A α n) : sigma (mix t x y) = mix t (sigma x) (sigma y) := by
  unfold mix; rw [sigma_add, sigma_smul, sigma_smul, sigma_mul, sigma_mul]

/-- e₁ and e₂ tell every setting of the dial apart: the e₁-part of mix t e₁ e₂ is −t. -/
theorem mix_units (hn : 2 ≤ n) (t : α) : (mix t (u ⟨0, by omega⟩ : A α n) (u ⟨1, by omega⟩)).v ⟨0, by omega⟩ = -t := by
  have ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
  unfold mix; rw [table, table, ite_eq_right ne, ite_eq_right ne.symm]
  simp only [add, smul, u, dl_self, dl_ne ne]
  unfold sg; simp; grind

/-- **The hand dial is rigid.** -/
theorem hand_dial (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) (h3 : (3 : α) ≠ 0) {s t : α} {L : A α n → A α n}
    (hadd : ∀ x y, L (add x y) = add (L x) (L y)) (hsmul : ∀ c x, L (smul c x) = smul c (L x))
    (onto : ∀ y, ∃ x, L x = y) (hmul : ∀ x y, L (mix s x y) = mix t (L x) (L y)) : s = t := by
  have hs := mix_units (α := α) hn s
  have ht := mix_units (α := α) hn t
  have key : mix s (u ⟨0, by omega⟩ : A α n) (u ⟨1, by omega⟩) = mix t (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) := by
    rcases theoremA hn h2 h3 ⟨hadd, hsmul, onto, fun x => by have := hmul x x; rwa [mix_sq, mix_sq] at this⟩ with h | h
    · have := hmul (u ⟨0, by omega⟩) (u ⟨1, by omega⟩); simpa only [h] using this
    · have := hmul (sigma (u ⟨0, by omega⟩)) (sigma (u ⟨1, by omega⟩))
      simp only [h, sigma_mix, sigma_sigma] at this; exact this
  rw [key, ht] at hs; grind
end dial

section rank
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] {n : Nat}
open Lean.Grind

/-- p·a + q·b + r·c. -/
def comb (p q r : α) (a b c : A α n) : A α n := add (add (smul p a) (smul q b)) (smul r c)

/-- a, b, c are linearly independent. -/
def Indep (a b c : A α n) : Prop := ∀ p q r : α, (comb p q r a b c).r = 0 → (∀ m, (comb p q r a b c).v m = 0) → p = 0 ∧ q = 0 ∧ r = 0

/-- A map of rank ≤ 2: no three of its images are independent. -/
def Thin (f : A α n → A α n) : Prop := ∀ x y z, ¬ Indep (f x) (f y) (f z)

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
/-- e_a·v, slot by slot: real part −v_a, slot a: v_r, slots above a keep v_m, slots below a turn its sign. -/
theorem um_all (a : Fin n) (v : A α n) : (mul (u a) v).r = - v.v a ∧ ∀ m, (mul (u a) v).v m = dl a m * v.r + v.v m * sg a m := by
  constructor
  · simp only [mul, u]
    rw [fsum_single _ a (by intro i hi; rw [dl_ne hi]; grind), dl_self]; grind
  · intro m; simp only [mul, u]
    rw [fsum_single (fun q => sg q m * dl a q) a (by intro i hi; simp only [dl_ne hi]; grind)]; simp only [dl_self]; grind
omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem um_self (a : Fin n) (v : A α n) : (mul (u a) v).v a = v.r := by
  rw [(um_all a v).2, dl_self]; unfold sg; simp; grind
omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem um_up {a m : Fin n} (h : a.val < m.val) (v : A α n) : (mul (u a) v).v m = v.v m := by
  rw [(um_all a v).2, dl_ne (by intro e; rw [e] at h; omega)]; unfold sg; simp [h]; grind
omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem um_dn {a m : Fin n} (h : m.val < a.val) (v : A α n) : (mul (u a) v).v m = - v.v m := by
  rw [(um_all a v).2, dl_ne (by intro e; rw [e] at h; omega)]; unfold sg
  have : ¬ a.val < m.val := by omega
  simp [h, this]; grind

/-- With a real part, x ↦ xv takes three independent values: (1 − e₁)v, (e₁ − e₂)v, e₃v. -/
theorem real_part (hn : 3 ≤ n) (v : A α n) (ht : Thin (fun x => mul x v)) : v.r = 0 := by
  apply Classical.byContradiction; intro s0
  have key : ∀ a b c : Fin n, a.val < b.val → b.val < c.val → False := by
    intro a b c hab hbc
    apply ht (add one (smul (-1) (u a))) (add (u a) (smul (-1) (u b))) (u c)
    intro p q r h0 hm
    simp only [comb, mul_add_left, mul_smul_left, one_mul] at h0 hm
    have ha := hm a; have hb := hm b; have hc := hm c
    simp only [add, smul, (um_all _ _).1] at h0
    simp only [add, smul, um_self, um_dn hab, um_dn (show a.val < c.val by omega)] at ha
    simp only [add, smul, um_self, um_up hab, um_dn hbc] at hb
    simp only [add, smul, um_self, um_up hbc, um_up (show a.val < c.val by omega)] at hc
    generalize v.r = s at *
    generalize v.v a = x at *
    generalize v.v b = y at *
    generalize v.v c = z at *
    have r0 : r = 0 := by grind
    subst r0
    have q0 : q = 0 := by
      apply Classical.byContradiction; intro q0
      have e : y = s := by grind
      subst e
      -- p(s + x) = q(x − s), p(x − s) = −q(s + x): multiply crosswise, q((s + x)² + (x − s)²) = 0
      have z1 : q * ((y + x) * (y + x) + (x - y) * (x - y)) = 0 := by grind
      have z2 : (y + x) * (y + x) + (x - y) * (x - y) = 0 := by grind
      have := msq x; have y2 : 0 < y * y := by
        have := msq y; have : y * y ≠ 0 := by grind
        grind
      grind
    subst q0
    exact ⟨by grind, rfl, rfl⟩
  exact key ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)

/-- Three non-zero units are too many. -/
theorem three_units (v : A α n) (h0 : v.r = 0) (ht : Thin (fun x => mul x v)) {p q r : Fin n} (h1 : p.val < q.val) (h2 : q.val < r.val)
    (hp : v.v p ≠ 0) (hq : v.v q ≠ 0) : v.v r = 0 := by
  apply Classical.byContradiction; intro hr
  apply ht one (u p) (u r)
  intro a b c _ hm
  have e1 := hm p; have e2 := hm q; have e3 := hm r
  simp only [comb, add, smul, one_mul, um_self, um_dn (show p.val < r.val by omega)] at e1
  simp only [comb, add, smul, one_mul, um_up h1, um_dn h2] at e2
  simp only [comb, add, smul, one_mul, um_self, um_up (show p.val < r.val by omega)] at e3
  rw [h0] at e1 e3
  have c1 : a - c = 0 := by grind
  have c2 : a + b - c = 0 := by grind
  have c3 : a + b = 0 := by grind
  exact ⟨by grind, by grind, by grind⟩

/-- Two non-zero units are equal and next to each other. -/
theorem two_units (v : A α n) (h0 : v.r = 0) (ht : Thin (fun x => mul x v)) {p q : Fin n} (h1 : p.val < q.val)
    (hp : v.v p ≠ 0) (hq : v.v q ≠ 0) : v.v p = v.v q ∧ q.val = p.val + 1 := by
  constructor
  · apply Classical.byContradiction; intro hd
    apply ht one (u p) (u q)
    intro a b c hr hm
    have e1 := hm p; have e2 := hm q
    simp only [comb, add, smul, one_mul, (um_all _ _).1] at hr
    simp only [comb, add, smul, one_mul, um_self, um_dn h1] at e1
    simp only [comb, add, smul, one_mul, um_self, um_up h1] at e2
    rw [h0] at hr e1 e2
    have c1 : a - c = 0 := by grind
    have c2 : a + b = 0 := by grind
    have c3 : a * (v.v p - v.v q) = 0 := by grind
    have a0 : a = 0 := by grind
    exact ⟨a0, by grind, by grind⟩
  · apply Classical.byContradiction; intro hd
    let m : Fin n := ⟨p.val + 1, by omega⟩
    have pm : p.val < m.val := by show p.val < p.val + 1; omega
    have mq : m.val < q.val := by show p.val + 1 < q.val; omega
    have m0 : v.v m = 0 := by
      apply Classical.byContradiction; intro h; exact hq (three_units v h0 ht pm mq hp h)
    apply ht one (u m) (u p)
    intro a b c hr hm
    have e1 := hm p; have e2 := hm q
    simp only [comb, add, smul, one_mul, (um_all _ _).1] at hr
    simp only [comb, add, smul, one_mul, um_self, um_dn pm] at e1
    simp only [comb, add, smul, one_mul, um_up mq, um_up h1] at e2
    rw [h0] at hr e1; rw [m0] at hr
    have c0 : c = 0 := by grind
    have c1 : a - b = 0 := by grind
    have c2 : a + b + c = 0 := by grind
    exact ⟨by grind, by grind, c0⟩

/-- **Where x ↦ xv has rank ≤ 2** (n ≥ 3): one unit, or two neighbours with equal weight. -/
theorem right_small (hn : 3 ≤ n) (v : A α n) (ht : Thin (fun x => mul x v)) (hv : v ≠ ⟨0, fun _ => 0⟩) :
    ∃ (k : Fin n) (t : α), t ≠ 0 ∧ (v = smul t (u k) ∨ ∃ k' : Fin n, k'.val = k.val + 1 ∧ v = smul t (add (u k) (u k'))) := by
  have h0 := real_part hn v ht
  have ⟨p, hp⟩ : ∃ p, v.v p ≠ 0 := by
    apply Classical.byContradiction; intro h
    exact hv (A.ext' h0 (fun m => by apply Classical.byContradiction; intro g; exact h ⟨m, g⟩))
  by_cases one' : ∀ m, m ≠ p → v.v m = 0
  · refine ⟨p, v.v p, hp, .inl (A.ext' ?_ ?_)⟩
    · rw [h0]; simp only [smul, u]; grind
    · intro m; simp only [smul, u]
      by_cases e : m = p
      · subst e; rw [dl_self]; grind
      · rw [one' m e, dl_ne e]; grind
  · have ⟨q, hq⟩ := Classical.not_forall.mp one'
    have ⟨qp, hq⟩ := Classical.not_imp.mp hq
    have pair : ∀ a b : Fin n, a.val < b.val → v.v a ≠ 0 → v.v b ≠ 0 →
        ∃ (k : Fin n) (t : α), t ≠ 0 ∧ (v = smul t (u k) ∨ ∃ k' : Fin n, k'.val = k.val + 1 ∧ v = smul t (add (u k) (u k'))) := by
      intro a b hab ha hb
      have ⟨eq, nb⟩ := two_units v h0 ht hab ha hb
      refine ⟨a, v.v a, ha, .inr ⟨b, nb, A.ext' ?_ ?_⟩⟩
      · rw [h0]; simp only [smul, add, u]; grind
      · intro m; simp only [smul, add, u]
        by_cases e : m = a
        · subst e; rw [dl_self, dl_ne (by intro e; rw [e] at hab; omega)]; grind
        · by_cases f : m = b
          · subst f; rw [dl_self, dl_ne e]; grind
          · have ne1 : m.val ≠ a.val := fun h => e (Fin.ext h)
            have ne2 : m.val ≠ b.val := fun h => f (Fin.ext h)
            have : v.v m = 0 := by
              apply Classical.byContradiction; intro g
              rcases Nat.lt_or_ge m.val a.val with l | l
              · exact hb (three_units v h0 ht l hab g ha)
              · have : b.val < m.val := by omega
                exact g (three_units v h0 ht hab this ha hb)
            rw [this, dl_ne e, dl_ne f]; grind
    rcases Nat.lt_trichotomy p.val q.val with l | l | l
    · exact pair p q l hp hq
    · exact absurd (Fin.ext l).symm qp
    · exact pair q p l hq hp

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem sg_pm {a b : Fin n} (h : a ≠ b) : (sg a b : α) = 1 ∨ (sg a b : α) = -1 := by
  have : a.val ≠ b.val := fun e => h (Fin.ext e)
  unfold sg
  by_cases l : a.val < b.val
  · left; simp [l]
  · right; have : b.val < a.val := by omega
    simp [l, this]

/-- **There x ↦ vx is not small**: three independent values. -/
theorem left_big (hn : 3 ≤ n) (k : Fin n) (t : α) (t0 : t ≠ 0) :
    ¬ Thin (fun x => mul (smul t (u k)) x) ∧
    ∀ k' : Fin n, k'.val = k.val + 1 → ¬ Thin (fun x => mul (smul t (add (u k) (u k'))) x) := by
  have mk : ∀ m : Fin n, m ≠ k → (mul (smul t (u k)) (u m) : A α n) = smul t (smul (sg k m) (u m)) := by
    intro m hm; rw [mul_smul_left, table, ite_eq_right (fun e => hm e.symm)]
  constructor
  · intro ht
    have ⟨m, hm⟩ : ∃ m : Fin n, m ≠ k := by
      by_cases e : k.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    apply ht one (u k) (u m)
    intro a b c hr hs
    have e1 := hs k; have e2 := hs m
    rw [show (fun x => mul (smul t (u k)) x) one = smul t (u k) from mul_one _, show (fun x => mul (smul t (u k)) x) (u m) = _ from mk m hm] at hr e1 e2
    simp only [mul_smul_left, table, ite_true] at hr e1 e2
    simp only [comb, add, smul, u, dl_self, dl_ne hm, dl_ne (fun e => hm e.symm : k ≠ m)] at hr e1 e2
    rcases sg_pm (α := α) (fun e => hm e.symm : k ≠ m) with s | s <;> rw [s] at e2 <;> exact ⟨by grind, by grind, by grind⟩
  · intro k' hk ht
    have kk : k ≠ k' := fun e => by have := congrArg Fin.val e; omega
    have ⟨m, hm, hm', ss⟩ : ∃ m : Fin n, m ≠ k ∧ m ≠ k' ∧ ((sg k m : α) = 1 ∧ (sg k' m : α) = 1 ∨ (sg k m : α) = -1 ∧ (sg k' m : α) = -1) := by
      by_cases e : k.val = 0
      · refine ⟨⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega, fun h => by have := congrArg Fin.val h; simp at this; omega, .inl ⟨?_, ?_⟩⟩
        · unfold sg; have : k.val < 2 := by omega
          simp [this]
        · unfold sg; have : k'.val < 2 := by omega
          simp [this]
      · refine ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega, fun h => by have := congrArg Fin.val h; simp at this; omega, .inr ⟨?_, ?_⟩⟩
        · unfold sg; have : 0 < k.val := by omega
          simp [this]
        · unfold sg; have : 0 < k'.val := by omega
          simp [this]
    have sk : (sg k' k : α) = -1 := by
      unfold sg; have h1 : ¬ k'.val < k.val := by omega
      have h2 : k.val < k'.val := by omega
      simp [h1, h2]
    apply ht one (u k) (u m)
    intro a b c hr hs
    have e1 := hs k; have e2 := hs m
    rw [show (fun x => mul (smul t (add (u k) (u k'))) x) one = smul t (add (u k) (u k')) from mul_one _] at hr e1 e2
    simp only [mul_smul_left, mul_add_left, table, ite_true, ite_eq_right kk.symm, ite_eq_right (fun e => hm e.symm : ¬ k = m), ite_eq_right (fun e => hm' e.symm : ¬ k' = m), sk] at hr e1 e2
    simp only [comb, add, smul, u, dl_self, dl_ne hm, dl_ne hm', dl_ne kk, dl_ne (fun e => hm e.symm : k ≠ m)] at hr e1 e2
    rcases ss with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rw [s1, s2] at e2 <;> exact ⟨by grind, by grind, by grind⟩

/-- **No value collapses on both sides**, at every rank n ≥ 3. -/
theorem one_side (hn : 3 ≤ n) (v : A α n) (hv : v ≠ ⟨0, fun _ => 0⟩) : ¬ (Thin (fun x => mul x v) ∧ Thin (fun x => mul v x)) := by
  rintro ⟨hr, hl⟩
  obtain ⟨k, t, t0, h | ⟨k', nb, h⟩⟩ := right_small hn v hr hv
  · subst h; exact (left_big hn k t t0).1 hl
  · subst h; exact (left_big hn k t t0).2 k' nb hl
end rank
end AN

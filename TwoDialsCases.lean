-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The square knows its dial, 2 of 4: some real part is 2, and from maps to the scaled data (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after TwoDialsData.lean. `Tn.no_two`: all q ≥ 2 and one of them 2 is impossible. `SqMap.two_dials`: a map between the dials t > t' > 0 gives the scaled data.
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {w v K : α}

/-- E ≤ S² (the class sums of `Cls`), and the pulls on q = 2, for one image x with its pull p. -/
theorem Cls.sum1' (C : Cls s q) {x : Fin n → α} {p : α} (h : ∀ a, x a ≠ 0 → p + fsum (fun b => if b = a then 0 else s b a * x b) = 0) :
    pr2 s q x - (fsum (fun a => ic 3 q a * x a) + fsum (fun a => ic 4 q a * x a)) * fsum (fun a => ic 2 q a * x a) = -(p * fsum (fun a => ic 2 q a * x a)) := by
  rw [← pull_wsum h (ic 2 q), ← fsum_ic2]
  have o := fsum_off (fun b a => ((ic 3 q b + ic 4 q b) * x b) * (ic 2 q a * x a)); rw [fsum_prod (fun b => (ic 3 q b + ic 4 q b) * x b) (fun a => ic 2 q a * x a)] at o
  rw [show fsum (fun a => ((ic 3 q a + ic 4 q a) * x a) * (ic 2 q a * x a)) = 0 from fsum_zero _ (fun a => by
    rcases C.cases a with ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ <;> rw [a2, a3, a4] <;> grind)] at o
  have e : fsum (fun a => fsum (fun b => if b = a then 0 else s b a * (x b * (ic 2 q a * x a)))) =
      pr2 s q x + (-1) * fsum (fun a => fsum (fun b => if b = a then 0 else ((ic 3 q b + ic 4 q b) * x b) * (ic 2 q a * x a))) := by
    unfold pr2; rw [← fsum_mul, ← fsum_add]; congr 1; funext a; rw [← fsum_mul, ← fsum_add]; congr 1; funext b; by_cases h : b = a
    · simp [h]; try grind
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      rcases C.cases a with ⟨qa, a2, _⟩ | ⟨_, a2, _⟩ | ⟨_, a2, _⟩
      · rcases C.cases b with ⟨_, b2, b3, b4⟩ | ⟨_, b2, b3, b4⟩ | ⟨_, b2, b3, b4⟩
        · rw [b2, b3, b4]; grind
        · rw [(C.beat b a (C.ne2 b2) qa).2, b2, b3, b4]; grind
        · rw [(C.beat b a (C.ne2 b2) qa).2, b2, b3, b4]; grind
      · rw [a2]; grind
      · rw [a2]; grind
  rw [e, o]; grind

/-- **Real parts 2 and up, and one of them is 2:** impossible. Then K < 2, the others are 3, and every image x of the inverse has S + 3u = 0 (S, u its sums over q = 2 and q = 3). -/
theorem Tn.no_two (f : Tn w v k K s s' q N q' X) (h2 : ∀ a, 2 ≤ q a) {a₀ : Fin n} (qa : q a₀ = 2) : False := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have t2 := two_ne (α := α)
  have kp := f.f.kp; have Kk := f.f.Kk
  have w2 := Wh.two (α := α)
  have w3 : Wh (3 : α) := by have := w2.add Wh.one; have e : (2 : α) + 1 = 3 := by grind
                             rwa [e] at this
  have K2 : K < 2 := by
    apply Classical.byContradiction; intro j
    have A := f.f.bA f.g' a₀; have B := f.f.bB a₀; have R := f.f.r_two a₀; have wr := Wh.nz (fun d => N d a₀)
    rw [qa] at A B
    generalize nz (fun d => N d a₀) = r at *
    have r3 : r ≤ 3 := by
      apply Classical.byContradiction; intro h
      have := w3.lt wr (by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ K - 2 by grind) (show 0 ≤ r - 4 by grind); grind
    have m := OrderedRing.mul_pos (show 0 < r - 1 by grind) (show 0 < K - k by grind)
    grind
  have three : ∀ a, q a ≠ 2 → 3 ≤ q a := fun a h => by have := w2.lt (f.f.h.wq a) (by have := h2 a; grind); grind
  have even : ∀ a b, a ≠ b → s a b = 1 → s b a = 1 → q a = 2 ∧ q b = 2 := by
    intro a b e u v
    have w := f.f.h.wt kp e; rw [u, v] at w; have qa := h2 a; have qb := h2 b
    have a1 : q a = 2 := Classical.byContradiction (fun j => by
      have := three a j; have := OrderedRing.mul_nonneg (show 0 ≤ q a - 3 by grind) (show 0 ≤ q b - 1 by grind); grind)
    have b1 : q b = 2 := Classical.byContradiction (fun j => by
      have := three b j; have := OrderedRing.mul_nonneg (show 0 ≤ q b - 3 by grind) (show 0 ≤ q a - 1 by grind); grind)
    exact ⟨a1, b1⟩
  have dec : ∀ x y, x ≠ y → ¬ (s x y = 1 ∧ s y x = 1) → (s x y = 1 ∧ s y x = -1) ∨ (s x y = -1 ∧ s y x = 1) := by
    intro x y e no; have g := f.g x y e
    rcases pm (f.f.h.sg x y e) with u | u <;> rcases pm (f.f.h.sg y x (Ne.symm e)) with v | v
    · exact absurd ⟨u, v⟩ no
    · exact Or.inl ⟨u, v⟩
    · exact Or.inr ⟨u, v⟩
    · rw [u, v] at g; grind
  have beat : ∀ b c, q b ≠ 2 → q c = 2 → s c b = 1 ∧ s b c = -1 ∧ q b < 4 := by
    intro b c hb hc
    have e : c ≠ b := fun j => hb (by rw [← j]; exact hc)
    have b3 := three b hb
    have wl := f.f.h.wle kp e; have wl' := f.f.h.wle kp (Ne.symm e)
    rcases dec c b e (fun j => hb (even c b e j.1 j.2).2) with ⟨u, v⟩ | ⟨u, v⟩
    · rw [u, v, hc] at wl'; exact ⟨u, v, by grind⟩
    · rw [u, v, hc] at wl'; grind
  have q3 : ∀ b, q b ≠ 2 → q b = 3 := by
    intro b hb; have b3 := three b hb; have b4 := (beat b a₀ hb qa).2.2
    apply Classical.byContradiction; intro j
    have := w3.lt (f.f.h.wq b) (by grind); grind
  have Rt : ∀ x y z, (x = y ∨ (q x = 2 ∧ q y = 2 ∧ s x y * s y x = -1)) → (y = z ∨ (q y = 2 ∧ q z = 2 ∧ s y z * s z y = -1)) → (x = z ∨ (q x = 2 ∧ q z = 2 ∧ s x z * s z x = -1)) := by
    intro x y z h h'
    rcases h with h | ⟨hx, hy, h⟩
    · rw [h]; exact h'
    rcases h' with h' | ⟨_, hz, h'⟩
    · rw [← h']; exact Or.inr ⟨hx, hy, h⟩
    by_cases xz : x = z
    · exact Or.inl xz
    have xy : y ≠ x := fun j => by have := f.f.h.sg x z xz; rw [j] at h h'; have : s x x * s x x = -1 := h; have := sq_nn (s x x); grind
    have yz : y ≠ z := fun j => by rw [j] at h'; have := sq_nn (s z z); grind
    have t : s y x * s x y = -1 := by grind
    obtain ⟨d, a1, a2, a3⟩ := f.f.h.share kp xy yz (by
      rw [t, h', hx, hy, hz]
      rw [opp (f.f.h.sg y x xy) t, opp (f.f.h.sg y z yz) h']; grind)
    have := f.f.h.tri xy yz xz a1 a2 a3
    rw [t, h'] at this; exact Or.inr ⟨hx, hz, by rw [this]; grind⟩
  have C : Cls s q := by
    refine ⟨f.f.h.sg, ?_, fun b c hb hc => ⟨(beat b c hb hc).1, (beat b c hb hc).2.1⟩, ?_, ?_, ?_, Rt⟩
    · intro a; by_cases j : q a = 2
      · exact Or.inl j
      · exact Or.inr (Or.inl (q3 a j))
    · intro b c hb hc
      have := q3 c (by rw [hc]; grind); grind
    · intro a b e ha
      rcases dec a b e (fun j => ha (even a b e j.1 j.2).1) with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g1, g2] <;> grind
    · intro a b e; by_cases j : s a b = 1 ∧ s b a = 1
      · exact Or.inl j
      · right; rcases dec a b e j with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g1, g2] <;> grind
  have i4 : ∀ a, ic 4 q a = 0 := by
    intro a; rcases C.cases a with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨h, _⟩
    · exact h
    · exact h
    · have := q3 a (by rw [h]; grind); grind
  have vp := f.f.vp.1
  have p := f.f.perp (fun a => q a - ic 2 q a) (fun d => by
    have h := f.f.px d
    have s1 := C.sum1' h
    have le := C.sumle (fun a => X a d)
    have s2 := pull_cancel h (ic 3 q) (ic 2 q) (fun b a e => by
      rcases C.cases a with ⟨qa, a2, a3, _⟩ | ⟨qa, a2, a3, _⟩ | ⟨qa, _⟩
      · rcases C.cases b with ⟨qb, b2, b3, _⟩ | ⟨qb, b2, b3, _⟩ | ⟨qb, _⟩
        · rw [a3, b3]; grind
        · rw [a2, a3, b2, b3, (C.beat b a (C.ne2 b2) qa).1]; grind
        · have := q3 b (by rw [qb]; grind); grind
      · rcases C.cases b with ⟨qb, b2, b3, _⟩ | ⟨qb, b2, b3, _⟩ | ⟨qb, _⟩
        · rw [a2, a3, b2, b3, (C.beat a b (C.ne2 a2) qb).1]; grind
        · rw [a2, a3, b2, b3, C.anti b a e (C.ne2 b2)]; grind
        · have := q3 b (by rw [qb]; grind); grind
      · have := q3 a (by rw [qa]; grind); grind) (fun a => by
        rcases C.cases a with ⟨_, a2, a3, _⟩ | ⟨_, a2, a3, _⟩ | ⟨_, a2, a3, _⟩ <;> rw [a2, a3] <;> grind)
    have z4 : fsum (fun a => ic 4 q a * X a d) = 0 := fsum_zero _ (fun a => by rw [i4 a]; grind)
    -- (0) in classes
    have s0 : 2 * fsum (fun a => ic 2 q a * X a d) + 3 * fsum (fun a => ic 3 q a * X a d) = -(v * q' d) := by
      have z := f.f.h'.z d; have e := f.f.wv
      have r : (fun a => X a d * (w * q a)) = fun a => w * (2 * (ic 2 q a * X a d) + 3 * (ic 3 q a * X a d)) := by
        funext a; rcases C.cases a with ⟨h, a2, a3, _⟩ | ⟨h, a2, a3, _⟩ | ⟨h, _⟩
        · rw [h, a2, a3]; grind
        · rw [h, a2, a3]; grind
        · have := q3 a (by rw [h]; grind); grind
      rw [r, fsum_mul, fsum_add, fsum_mul, fsum_mul] at z
      generalize fsum (fun a => ic 2 q a * X a d) = S at *
      generalize fsum (fun a => ic 3 q a * X a d) = u at *
      have : v * (w * (2 * S + 3 * u)) = (w * v) * (2 * S + 3 * u) := by grind
      rw [z, e] at this; grind
    have r : (fun a => (q a - ic 2 q a) * X a d) = fun a => ic 2 q a * X a d + 3 * (ic 3 q a * X a d) := by
      funext a; rcases C.cases a with ⟨h, a2, a3, _⟩ | ⟨h, a2, a3, _⟩ | ⟨h, _⟩
      · rw [h, a2, a3]; grind
      · rw [h, a2, a3]; grind
      · have := q3 a (by rw [h]; grind); grind
    rw [r, fsum_add, fsum_mul]; rw [z4] at s1
    have pn := f.pos' d
    generalize fsum (fun a => ic 2 q a * X a d) = S at *
    generalize fsum (fun a => ic 3 q a * X a d) = u at *
    by_cases h0 : q' d = 0
    · rw [h0] at s2 s0
      rcases nzd _ _ (show S * u = 0 by grind) with j | j <;> rw [j] at s0 ⊢ <;> grind
    · have := last_alg (S := S) (u := u) (v := 0) (Q := v * q' d) (OrderedRing.mul_pos vp (by grind)) s1 le (by grind) (by grind) (by grind)
      grind) a₀
  rcases C.cases a₀ with ⟨h, a2, _⟩ | ⟨h, a2, _⟩ | ⟨h, a2, _⟩ <;> rw [h, a2] at p <;> grind

end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {t t' : α} {L M : A α n → A α n}

/-- From a map between the dials t and t' to the scaled data. -/
theorem SqMap.two_dials (H : SqMap s s' L) (K : SqMap s' s M) (ml : ∀ x, M (L x) = x) (lm : ∀ y, L (M y) = y) (h0 : 0 < t') (h1 : t' < t) (two : ∀ d : Fin n, ∃ e, e ≠ d)
    (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = t' * t') :
    Tw (t * t'⁻¹) (t' * t⁻¹) (4 * (t⁻¹ * t⁻¹)) (4 * (t'⁻¹ * t'⁻¹)) (fun a b => s a b * t⁻¹) (fun a b => s' a b * t'⁻¹) (fun a => 2 * t⁻¹ * (L (eU a)).r) (fun d a => (L (eU a)).v d)
      (fun d => 2 * t'⁻¹ * (M (eU d)).r) (fun a d => (M (eU d)).v a) := by
  have h2 := two_ne (α := α)
  have l01 := OrderedRing.zero_lt_one (R := α)
  have tn : t ≠ 0 := by intro j; rw [j] at h1; grind
  have tn' : t' ≠ 0 := by intro j; rw [j] at h0; grind
  have ti : t * t⁻¹ = 1 := by grind
  have ti' : t' * t'⁻¹ = 1 := by grind
  have S := H.side K ml lm tn hs
  have S' := K.side H lm ml tn' hs'
  have T := fun d => K.tj_eq H lm ml (eU d)
  have ip : 0 < t⁻¹ := by
    apply Classical.byContradiction; intro j
    have := OrderedRing.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ -t⁻¹ by grind); grind
  have ip' : 0 < t'⁻¹ := by
    apply Classical.byContradiction; intro j
    have := OrderedRing.mul_nonneg (show 0 ≤ t' by grind) (show 0 ≤ -t'⁻¹ by grind); grind
  generalize hi : t⁻¹ = i at *
  generalize hj : t'⁻¹ = j at *
  have r1 : (fun a b => t' * i * (s' a b * j)) = fun a b => s' a b * i := by
    funext a b; have : t' * i * (s' a b * j) = (t' * j) * (s' a b * i) := by grind
    rw [this, ti']; grind
  have r2 : (fun d => t' * i * (2 * j * (M (eU d)).r)) = fun d => 2 * i * (M (eU d)).r := by
    funext d; have : t' * i * (2 * j * (M (eU d)).r) = (t' * j) * (2 * i * (M (eU d)).r) := by grind
    rw [this, ti']; grind
  have r3 : (fun a b => t * j * (s a b * i)) = fun a b => s a b * j := by
    funext a b; have : t * j * (s a b * i) = (t * i) * (s a b * j) := by grind
    rw [this, ti]; grind
  have r4 : (fun a => t * j * (2 * i * (L (eU a)).r)) = fun a => 2 * j * (L (eU a)).r := by
    funext d; have : t * j * (2 * i * (L (eU d)).r) = (t * i) * (2 * j * (L (eU d)).r) := by grind
    rw [this, ti]; grind
  refine ⟨by rw [r1, r2]; exact S, by rw [r3, r4]; exact S', ?_, ?_, ?_, ?_, ?_, ?_, ?_, two⟩
  · intro a c; have := congrArg (fun z => A.v z c) (ml (eU a)); rw [expand K.add K.smul (K.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this
  · intro d e; have := congrArg (fun z => A.v z e) (lm (eU d)); rw [expand H.add H.smul (H.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this
  · -- the first trace
    intro d; have T := T d; rw [tj_coord, tj_coord] at T
    have l : (fun e => if e = d then 0 else s' d e * j) = fun e => j * (2 * (eU d : A α n).r + cross s' (eU d) e) := by
      funext e; rw [cross_eU]; by_cases h : e = d
      · rw [ite_eq_left h, ite_eq_left (by rw [h])]; simp only [eU]; grind
      · rw [ite_eq_right h, ite_eq_right (fun k => h (Fin.ext k).symm)]; simp only [eU]; grind
    have r : (fun a => 2 * j * (M (eU d)).r + fsum (fun c => if c = a then 0 else (t * j * (s c a * i)) * (M (eU d)).v c)) = fun a => j * (2 * (M (eU d)).r + cross s (M (eU d)) a) := by
      funext a
      have : (fun c => if c = a then 0 else (t * j * (s c a * i)) * (M (eU d)).v c) = fun c => j * ((if c.val = a.val then 0 else s c a) * (M (eU d)).v c) := by
        funext c; by_cases h : c = a
        · simp [h]; try grind
        · rw [ite_eq_right h, ite_eq_right (fun k => h (Fin.ext k))]
          have : t * j * (s c a * i) * (M (eU d)).v c = (t * i) * (j * (s c a * (M (eU d)).v c)) := by grind
          rw [this, ti]; grind
      rw [this, fsum_mul]; unfold cross; grind
    rw [l, r, fsum_mul, fsum_mul]
    have z : (eU d : A α n).r = 0 := rfl
    rw [z] at T ⊢; grind
  · have : t * j * (t' * i) = (t * i) * (t' * j) := by grind
    rw [this, ti, ti']; grind
  · have : t * j * (t * j) * (4 * (i * i)) = (t * i) * (t * i) * (4 * (j * j)) := by grind
    rw [this, ti]; grind
  · have := OrderedRing.mul_pos (show 0 < t - t' by grind) ip'; grind
  · have := OrderedRing.mul_pos ip ip; grind

end zeros
end AN

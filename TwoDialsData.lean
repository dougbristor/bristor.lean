-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The square knows its dial, 1 of 4: a map between two dials, scaled (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after DialCases.lean and DialMaps.lean. A map that keeps squares, from a rule with e_a e_b = ±t e_b to one with ±t' e_b. Scaled: signs s, s', w = t/t', v = t'/t, k = 4/t², K = 4/t'² (`Tw`), and w > 1 (the other
way round is the inverse). q_a = (2/t) Re L(e_a) and q'_d = (2/t') Re L⁻¹(f_d) are whole numbers.

  * `Tw.bB`, `Tw.bA`   K (r − 1 + q²) ≤ (r − 1)(k + q²), and K (r − 1) ≤ k + q² when no pair in the target has both signs −; r is the number of entries of an image
  * `Tw.qn`            no real part of an image of L is 0;   `Tn` is the form after flips: q ≥ 1, q' ≥ 0, no pair (−,−)
  * `Tn.zero_uniq`     at most one real part of the inverse is 0;   `Tn.at_zero` then everything has + towards that unit, and all q' ≤ K
  * `Tn.no_one`        some q = 1: impossible
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-! ### One image x with its pulls -/

/-- The pulls on the entries of one image x, weighted and summed. -/
theorem pull_wsum {x : Fin n → α} {p : α} (h : ∀ a, x a ≠ 0 → p + fsum (fun b => if b = a then 0 else s b a * x b) = 0) (w : Fin n → α) :
    fsum (fun a => fsum (fun b => if b = a then 0 else s b a * (x b * (w a * x a)))) = -(p * fsum (fun a => w a * x a)) := by
  have : (fun a => fsum (fun b => if b = a then 0 else s b a * (x b * (w a * x a)))) = fun a => -p * (w a * x a) := by
    funext a
    have e : fsum (fun b => if b = a then 0 else s b a * (x b * (w a * x a))) = (w a * x a) * fsum (fun b => if b = a then 0 else s b a * x b) := by
      rw [← fsum_mul]; congr 1; funext b; by_cases j : b = a
      · simp [j]; try grind
      · rw [ite_eq_right j, ite_eq_right j]; grind
    rw [e]; by_cases j : x a = 0
    · rw [j]; grind
    · have := h a j; grind
  rw [this, fsum_mul]; grind

/-- Units of the class w cancel among themselves, and the others pull with a known sign r. -/
theorem pull_cancel {x : Fin n → α} {p : α} (h : ∀ a, x a ≠ 0 → p + fsum (fun b => if b = a then 0 else s b a * x b) = 0) (w r : Fin n → α)
    (h0 : ∀ b a, b ≠ a → w a * (s b a - r b) + w b * (s a b - r a) = 0) (h1 : ∀ a, r a * w a = 0) :
    fsum (fun a => r a * x a) * fsum (fun a => w a * x a) = -(p * fsum (fun a => w a * x a)) := by
  rw [← pull_wsum h w]
  have o := fsum_off (fun b a => (r b * x b) * (w a * x a)); rw [fsum_prod (fun b => r b * x b) (fun a => w a * x a)] at o
  rw [show fsum (fun a => (r a * x a) * (w a * x a)) = 0 from fsum_zero _ (fun a => by have := h1 a; grind)] at o
  have an := fsum_anti (fun b a => s b a * (x b * (w a * x a)) - (r b * x b) * (w a * x a)) (fun b a e => by
    have := h0 b a e
    have : (w a * (s b a - r b) + w b * (s a b - r a)) * (x a * x b) = 0 := by rw [this]; grind
    grind)
  have e : fsum (fun a => fsum (fun b => if b = a then 0 else s b a * (x b * (w a * x a)) - (r b * x b) * (w a * x a))) =
      fsum (fun a => fsum (fun b => if b = a then 0 else s b a * (x b * (w a * x a)))) + (-1) * fsum (fun a => fsum (fun b => if b = a then 0 else (r b * x b) * (w a * x a))) := by
    rw [← fsum_mul, ← fsum_add]; congr 1; funext a; rw [← fsum_mul, ← fsum_add]; congr 1; funext b; by_cases h : b = a
    · simp [h]; try grind
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; grind
  rw [an, o] at e; grind

/-- Units that split into two sides, oriented inside and (+,+) across: an image with p ≠ 0 has the same sum on both sides. -/
theorem pull_split {x : Fin n → α} {p : α} (h : ∀ a, x a ≠ 0 → p + fsum (fun b => if b = a then 0 else s b a * x b) = 0) (hp : p ≠ 0) {ε : Fin n → α} (he : ∀ a, ε a * ε a = 1)
    (sg : ∀ a b, a ≠ b → s a b * s a b = 1) (hs : ∀ a b, a ≠ b → s a b + s b a = 1 - ε a * ε b) : fsum (fun a => ε a * x a) = 0 := by
  have h2 := two_ne (α := α)
  have e : fsum (fun a => fsum (fun b => if b = a then 0 else (s b a * ε a + s a b * ε b) * (x b * x a))) =
      fsum (fun a => fsum (fun b => if b = a then 0 else s b a * (x b * (ε a * x a)))) + fsum (fun a => fsum (fun b => if b = a then 0 else s a b * (x a * (ε b * x b)))) := by
    rw [← fsum_add]; congr 1; funext a; rw [← fsum_add]; congr 1; funext b; by_cases h : b = a
    · simp [h]; try grind
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; grind
  rw [fsum_turned (fun b a => s b a * (x b * (ε a * x a))), pull_wsum h ε] at e
  rw [fsum_zero _ (fun a => fsum_zero _ (fun b => by
    by_cases h : b = a
    · simp [h]
    · rw [ite_eq_right h, split_alg (he a) (he b) (sg b a h) (sg a b (Ne.symm h)) (hs b a h)]; grind))] at e
  exact (nzd _ _ (show (2 * p) * fsum (fun a => ε a * x a) = 0 by grind)).resolve_left (by intro j; exact hp ((nzd _ _ j).resolve_left h2))

/-- 2|xy| ≤ x² + y² over the pairs of entries that are not 0. -/
theorem pairs_le (u : Fin n → α) (τ : Fin n → Fin n → α) (ht : ∀ c d, c ≠ d → τ c d * τ c d = 1) :
    fsum (fun d => fsum (fun c => if c = d then 0 else τ c d * (u c * u d))) ≤ (nz u - 1) * fsum (fun d => u d * u d) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  let j : Fin n → α := fun d => 1 - ind (u d)
  have o1 := fsum_off (fun c d => (u c * u c) * j d); rw [fsum_prod (fun c => u c * u c) j] at o1
  have o2 := fsum_off (fun c d => j c * (u d * u d)); rw [fsum_prod j (fun d => u d * u d)] at o2
  have dg : (fun d => (u d * u d) * j d) = fun d => u d * u d := by
    funext d; show u d * u d * (1 - ind (u d)) = _; by_cases h : u d = 0
    · rw [h]; grind
    · rw [ind_n h]; grind
  have dg' : (fun d => j d * (u d * u d)) = fun d => u d * u d := by rw [← dg]; funext d; grind
  rw [dg] at o1; rw [dg'] at o2
  have le : fsum (fun d => fsum (fun c => 2 * (if c = d then 0 else τ c d * (u c * u d)))) ≤
      fsum (fun d => fsum (fun c => (if c = d then 0 else (u c * u c) * j d) + (if c = d then 0 else j c * (u d * u d)))) := by
    refine fsum_mono (fun d => fsum_mono (fun c => ?_))
    by_cases h : c = d
    · simp [h]; try grind
    · simp only [ite_eq_right h]
      show 2 * (τ c d * (u c * u d)) ≤ u c * u c * (1 - ind (u d)) + (1 - ind (u c)) * (u d * u d)
      by_cases hc : u c = 0
      · rw [hc, ind_z rfl]; grind
      · by_cases hd : u d = 0
        · rw [hd, ind_z rfl]; grind
        · rw [ind_n hc, ind_n hd]
          have a := ht c d h
          have : (u c - τ c d * u d) * (u c - τ c d * u d) = u c * u c - 2 * (τ c d * (u c * u d)) + (τ c d * τ c d) * (u d * u d) := by grind
          rw [a] at this
          have := OrderedRing.sq_nonneg (a := u c - τ c d * u d); grind
  have e1 : fsum (fun d => fsum (fun c => 2 * (if c = d then 0 else τ c d * (u c * u d)))) = 2 * fsum (fun d => fsum (fun c => if c = d then 0 else τ c d * (u c * u d))) := by
    rw [← fsum_mul]; congr 1; funext d; rw [fsum_mul]
  have e2 : fsum (fun d => fsum (fun c => (if c = d then 0 else (u c * u c) * j d) + (if c = d then 0 else j c * (u d * u d)))) =
      fsum (fun d => fsum (fun c => if c = d then 0 else (u c * u c) * j d)) + fsum (fun d => fsum (fun c => if c = d then 0 else j c * (u d * u d))) := by
    rw [← fsum_add]; congr 1; funext d; rw [fsum_add]
  rw [e1, e2, o1, o2] at le
  have : fsum j = nz u := rfl
  rw [this] at le; grind

end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-! ### Two dials -/

/-- **A map between two dials, scaled.** s, s' are signs, w = t/t', v = t'/t, k = 4/t², K = 4/t'². With w = v = 1 this is `Dat`. The target's rule enters the first side as v s', the source's enters the second as w s.
`t1` is the first trace, that of y ↦ xy + yx, for the images of the inverse. -/
structure Tw (w v k K : α) (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) (X : Fin n → Fin n → α) : Prop where
  h : Side k s (fun a b => v * s' a b) q N (fun d => v * q' d)
  h' : Side K s' (fun a b => w * s a b) q' (fun a d => X a d) (fun a => w * q a)
  i : ∀ a c, fsum (fun d => N d a * X c d) = if c = a then 1 else 0
  i' : ∀ d e, fsum (fun a => X a d * N e a) = if e = d then 1 else 0
  t1 : ∀ d, fsum (fun e => if e = d then 0 else s' d e) = q' d + fsum (fun a => q' d + fsum (fun c => if c = a then 0 else (w * s c a) * X c d))
  wv : w * v = 1
  kK : K = w * w * k
  w1 : 1 < w
  kp : 0 < k
  two : ∀ d : Fin n, ∃ e, e ≠ d

variable {w v K : α}

theorem Tw.vp (f : Tw w v k K s s' q N q' X) : 0 < v ∧ v < 1 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have a := f.wv; have b := f.w1
  have vp : 0 < v := by
    apply Classical.byContradiction; intro j
    have := OrderedRing.mul_nonneg (show 0 ≤ w by grind) (show 0 ≤ -v by grind); grind
  refine ⟨vp, ?_⟩
  have := OrderedRing.mul_pos (show 0 < w - 1 by grind) vp; grind

theorem Tw.Kk (f : Tw w v k K s s' q N q' X) : k < K := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have b := f.w1; have p := OrderedRing.mul_pos (show 0 < w - 1 by grind) (show 0 < w + 1 by grind)
  have := OrderedRing.mul_pos p f.kp; rw [f.kK]; grind

/-- An image of the inverse feels the source's rule: v q'_d + Σ s_ca x_c = 0 on its entries. -/
theorem Tw.px (f : Tw w v k K s s' q N q' X) (d a : Fin n) (h : X a d ≠ 0) : v * q' d + fsum (fun c => if c = a then 0 else s c a * X c d) = 0 := by
  have p := f.h'.pull a d h; have e := f.wv
  have : (fun c => if c = a then 0 else (w * s c a) * X c d) = fun c => w * (if c = a then 0 else s c a * X c d) := by
    funext c; by_cases j : c = a
    · simp [j]; try grind
    · rw [ite_eq_right j, ite_eq_right j]; grind
  rw [this, fsum_mul] at p
  have : v * (q' d + w * fsum (fun c => if c = a then 0 else s c a * X c d)) = 0 := by rw [p]; grind
  have : v * q' d + (w * v) * fsum (fun c => if c = a then 0 else s c a * X c d) = 0 := by grind
  rw [e] at this; grind

/-- An image of L feels the target's rule: w q_a + Σ s'_cd u_c = 0 on its entries. -/
theorem Tw.pn (f : Tw w v k K s s' q N q' X) (a d : Fin n) (h : N d a ≠ 0) : w * q a + fsum (fun c => if c = d then 0 else s' c d * N c a) = 0 := by
  have p := f.h.pull d a h; have e := f.wv
  have : (fun c => if c = d then 0 else (v * s' c d) * N c a) = fun c => v * (if c = d then 0 else s' c d * N c a) := by
    funext c; by_cases j : c = d
    · simp [j]; try grind
    · rw [ite_eq_right j, ite_eq_right j]; grind
  rw [this, fsum_mul] at p
  have : w * (q a + v * fsum (fun c => if c = d then 0 else s' c d * N c a)) = 0 := by rw [p]; grind
  have : w * q a + (w * v) * fsum (fun c => if c = d then 0 else s' c d * N c a) = 0 := by grind
  rw [e] at this; grind

/-- The second trace, with the signs alone: Σ s'_cd s'_dc u_c u_d = w² (r − 1 + q²). -/
theorem Tw.tw (f : Tw w v k K s s' q N q' X) (a : Fin n) :
    fsum (fun d => fsum (fun c => if c = d then 0 else (s' c d * s' d c) * (N c a * N d a))) = w * w * (nz (fun d => N d a) - 1 + q a * q a) := by
  have e := f.wv; have t := f.h.tf a
  have : (fun d => fsum (fun c => if c = d then 0 else v * s' c d * (v * s' d c) * (N c a * N d a))) = fun d => (v * v) * fsum (fun c => if c = d then 0 else (s' c d * s' d c) * (N c a * N d a)) := by
    funext d; rw [← fsum_mul]; congr 1; funext c; by_cases j : c = d
    · simp [j]; try grind
    · rw [ite_eq_right j, ite_eq_right j]; grind
  rw [this, fsum_mul] at t; rw [← t]
  generalize fsum (fun d => fsum (fun c => if c = d then 0 else (s' c d * s' d c) * (N c a * N d a))) = G at *
  have : w * w * (v * v * G) = (w * v) * (w * v) * G := by grind
  rw [this, e]; grind

/-- **(B)** K (r − 1 + q²) ≤ (r − 1)(k + q²). -/
theorem Tw.bB (f : Tw w v k K s s' q N q' X) (a : Fin n) : K * (nz (fun d => N d a) - 1 + q a * q a) ≤ (nz (fun d => N d a) - 1) * (k + q a * q a) := by
  have p := pairs_le (fun d => N d a) (fun c d => s' c d * s' d c) (fun c d e => by
    have := f.h'.sg c d e; have := f.h'.sg d c (Ne.symm e)
    have r : s' c d * s' d c * (s' c d * s' d c) = (s' c d * s' c d) * (s' d c * s' d c) := by grind
    rw [r, f.h'.sg c d e, this]; grind)
  rw [f.tw a] at p; have o := f.h.one a; have kp := f.kp
  have q1 := OrderedRing.mul_nonneg (Std.le_of_lt kp) (show 0 ≤ (nz (fun d => N d a) - 1) * fsum (fun d => N d a * N d a) - w * w * (nz (fun d => N d a) - 1 + q a * q a) by grind)
  rw [← o, f.kK]; grind

/-- **(A)** K (r − 1) ≤ k + q², if no pair in the target has both signs −. -/
theorem Tw.bA (f : Tw w v k K s s' q N q' X) (g : Gd s') (a : Fin n) : K * (nz (fun d => N d a) - 1) ≤ k + q a * q a := by
  have p := pull_wsum (f.pn a) (fun _ => 1); simp only [Semiring.one_mul] at p
  have p' := fsum_turned (fun c d => s' c d * (N c a * N d a)); rw [p] at p'
  have o := fsum_off (fun c d => N c a * N d a); rw [fsum_prod (fun c => N c a) (fun d => N d a)] at o
  have all : fsum (fun d => fsum (fun c => if c = d then 0 else N c a * N d a)) - fsum (fun d => fsum (fun c => if c = d then 0 else s' c d * (N c a * N d a)))
      - fsum (fun d => fsum (fun c => if c = d then 0 else s' d c * (N d a * N c a))) + fsum (fun d => fsum (fun c => if c = d then 0 else (s' c d * s' d c) * (N c a * N d a))) = 0 := by
    have : ∀ w x y z : Fin n → Fin n → α, fsum (fun d => fsum (w d)) - fsum (fun d => fsum (x d)) - fsum (fun d => fsum (y d)) + fsum (fun d => fsum (z d)) =
        fsum (fun d => fsum (fun c => w d c + (-1) * x d c + (-1) * y d c + z d c)) := by
      intro w x y z
      have : (fun d => fsum (fun c => w d c + (-1) * x d c + (-1) * y d c + z d c)) = fun d => fsum (w d) + (-1) * fsum (x d) + (-1) * fsum (y d) + fsum (z d) := by
        funext d; rw [fsum_add, fsum_add, fsum_add, fsum_mul, fsum_mul]
      rw [this, fsum_add, fsum_add, fsum_add, fsum_mul, fsum_mul]; grind
    rw [this]
    refine fsum_zero _ (fun d => fsum_zero _ (fun c => ?_))
    by_cases h : c = d
    · simp [h]; try grind
    · simp only [ite_eq_right h]; have := g c d h
      have : ((1 - s' c d) * (1 - s' d c)) * (N c a * N d a) = 0 := by rw [this]; grind
      grind
  rw [o, p, p', f.tw a] at all
  have l := f.h.one a; have kK := f.kK
  generalize fsum (fun d => N d a) = T at *
  generalize fsum (fun d => N d a * N d a) = Z at *
  generalize nz (fun d => N d a) = r at *
  have e : (T + w * q a) * (T + w * q a) = Z - w * w * (r - 1) := by grind
  have s0 := OrderedRing.mul_nonneg (Std.le_of_lt f.kp) (OrderedRing.sq_nonneg (a := T + w * q a))
  have e' : k * ((T + w * q a) ^ 2) = k * Z - w * w * k * (r - 1) := by
    have : (T + w * q a) ^ 2 = (T + w * q a) * (T + w * q a) := by grind
    rw [this, e]; grind
  rw [kK]; grind

/-- An image with one entry only would force the two dials to agree. -/
theorem Side.lone (m : Side k s s' q N q') (kp : 0 < k) {a d d' b : Fin n} (only : ∀ e, e ≠ d → N e a = 0) (nd : N d a ≠ 0) (e : d' ≠ d) (hb : N d' b ≠ 0) : s' d d' * s' d d' = 1 := by
  have kn : k ≠ 0 := by intro j; rw [j] at kp; grind
  have p := m.pull d a nd
  rw [fsum_zero _ (fun c => by by_cases j : c = d
                               · simp [j]
                               · rw [ite_eq_right j, only c j]; grind)] at p
  have q0 : q a = 0 := by grind
  have o := m.one a; rw [q0, fsum_single _ d (fun c hc => by rw [only c hc]; grind)] at o
  have one : N d a * N d a = 1 := by
    have := (nzd _ _ (show k * (N d a * N d a - 1) = 0 by grind)).resolve_left kn; grind
  have t := m.out d' a b (only d' e) hb
  rw [q0, fsum_single _ d (fun c hc => by by_cases j : c = d'
                                          · simp [j]
                                          · rw [ite_eq_right j, only c hc]; grind), ite_eq_right (Ne.symm e)] at t
  have ab : a ≠ b := fun j => hb (by rw [← j]; exact only d' e)
  have g := m.sg a b ab
  have : (s' d d' * N d a) * (s' d d' * N d a) = 1 := by
    have : s' d d' * N d a = s a b := by grind
    rw [this, g]
  have : (s' d d' * s' d d') * (N d a * N d a) = 1 := by grind
  rw [one] at this; grind

/-- An entry that is alone: r = 1 leaves nothing else. -/
theorem one_entry {u : Fin n → α} {d : Fin n} (hd : u d ≠ 0) (h : nz u ≤ 1) (e : Fin n) (he : e ≠ d) : u e = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  apply Classical.byContradiction; intro j
  have g := fsum_ge2 (fun d => 1 - ind (u d)) (fun i => by rcases ind01 (u i) with w | w <;> rw [w] <;> grind) he
  simp only [ind_n hd, ind_n j] at g
  have : fsum (fun d => 1 - ind (u d)) = nz u := rfl
  rw [this] at g; grind

/-- No image of the inverse has only one entry. -/
theorem Tw.xn (f : Tw w v k K s s' q N q' X) {d a : Fin n} (nd : X a d ≠ 0) (h : nz (fun a => X a d) ≤ 1) : False := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨a', e⟩ := f.two a
  have i := f.i a' a'; simp only [ite_true] at i
  obtain ⟨b, hb⟩ := fsum_ne _ (by rw [i]; grind : fsum (fun d => N d a' * X a' d) ≠ 0)
  have nb : X a' b ≠ 0 := by intro j; apply hb; simp only [j]; grind
  have Kp : 0 < K := by have := f.Kk; have := f.kp; grind
  have t := f.h'.lone Kp (one_entry (u := fun a => X a d) nd h) nd e nb
  have g := f.h.sg a a' (Ne.symm e)
  have : w * s a a' * (w * s a a') = w * w * (s a a' * s a a') := by grind
  rw [this, g] at t
  have := f.w1; have := OrderedRing.mul_pos (show 0 < w - 1 by grind) (show 0 < w + 1 by grind); grind

end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {w v K : α}

/-- Every image of L has at least two entries. -/
theorem Tw.r_two (f : Tw w v k K s s' q N q' X) (a : Fin n) : 2 ≤ nz (fun d => N d a) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  apply Classical.byContradiction; intro no
  have r1 : nz (fun d => N d a) ≤ 1 := by
    apply Classical.byContradiction; intro j
    have := (Wh.one (α := α)).lt (Wh.nz (fun d => N d a)) (by grind); grind
  have i := f.i a a; simp only [ite_true] at i
  obtain ⟨d, hd⟩ := fsum_ne _ (by rw [i]; grind : fsum (fun d => N d a * X a d) ≠ 0)
  have nd : N d a ≠ 0 := by intro j; apply hd; simp only [j]; grind
  obtain ⟨d', e⟩ := f.two d
  have i := f.i' d' d'; simp only [ite_true] at i
  obtain ⟨b, hb⟩ := fsum_ne _ (by rw [i]; grind : fsum (fun a => X a d' * N d' a) ≠ 0)
  have nb : N d' b ≠ 0 := by intro j; apply hb; simp only [j]; grind
  have t := f.h.lone f.kp (one_entry nd r1) nd e nb
  have g := f.h'.sg d d' (Ne.symm e); have vp := f.vp
  have : v * s' d d' * (v * s' d d') = v * v * (s' d d' * s' d d') := by grind
  rw [this, g] at t
  have := OrderedRing.mul_pos vp.1 (show 0 < 1 - v by grind); grind

/-- Every image of L has a real part that is not 0. -/
theorem Tw.qn (f : Tw w v k K s s' q N q' X) (a : Fin n) : q a ≠ 0 := by
  intro h
  have b := f.bB a; rw [h] at b; have r := f.r_two a
  have := OrderedRing.mul_pos (show 0 < nz (fun d => N d a) - 1 by have := OrderedRing.zero_lt_one (R := α); grind) (show 0 < K - k by have := f.Kk; grind); grind

/-- Flips e_a ↦ ε_a e_a and f_d ↦ δ_d f_d. -/
theorem Tw.flip (f : Tw w v k K s s' q N q' X) {ε δ : Fin n → α} (he : ∀ a, ε a * ε a = 1) (hd : ∀ d, δ d * δ d = 1) :
    Tw w v k K (fun a b => ε a * s a b) (fun d e => δ d * s' d e) (fun a => ε a * q a) (fun d a => δ d * N d a * ε a) (fun d => δ d * q' d) (fun a d => ε a * X a d * δ d) := by
  have r1 : (fun a b => v * (δ a * s' a b)) = fun a b => δ a * (v * s' a b) := by funext a b; grind
  have r2 : (fun d => v * (δ d * q' d)) = fun d => δ d * (v * q' d) := by funext d; grind
  have r3 : (fun a b => w * (ε a * s a b)) = fun a b => ε a * (w * s a b) := by funext a b; grind
  have r4 : (fun a => w * (ε a * q a)) = fun a => ε a * (w * q a) := by funext a; grind
  refine ⟨by rw [r1, r2]; exact f.h.flip he hd, by rw [r3, r4]; exact f.h'.flip hd he, ?_, ?_, ?_, f.wv, f.kK, f.w1, f.kp, f.two⟩
  · intro a c
    have : (fun d => δ d * N d a * ε a * (ε c * X c d * δ d)) = fun d => (ε a * ε c) * (N d a * X c d) := by
      funext d; have h1 := hd d
      have : δ d * N d a * ε a * (ε c * X c d * δ d) = (δ d * δ d) * ((ε a * ε c) * (N d a * X c d)) := by grind
      rw [this, h1]; grind
    rw [this, fsum_mul, f.i a c]; by_cases h : c = a
    · rw [h]; have := he a; simp; grind
    · rw [ite_eq_right h]; grind
  · intro d e
    have : (fun a => ε a * X a d * δ d * (δ e * N e a * ε a)) = fun a => (δ d * δ e) * (X a d * N e a) := by
      funext a; have h1 := he a
      have : ε a * X a d * δ d * (δ e * N e a * ε a) = (ε a * ε a) * ((δ d * δ e) * (X a d * N e a)) := by grind
      rw [this, h1]; grind
    rw [this, fsum_mul, f.i' d e]; by_cases h : e = d
    · rw [h]; have := hd d; simp; grind
    · rw [ite_eq_right h]; grind
  · intro d
    have l : (fun e => if e = d then 0 else δ d * s' d e) = fun e => δ d * (if e = d then 0 else s' d e) := by
      funext e; by_cases h : e = d
      · simp [h]; try grind
      · rw [ite_eq_right h, ite_eq_right h]
    have r : (fun a => δ d * q' d + fsum (fun c => if c = a then 0 else w * (ε c * s c a) * (ε c * X c d * δ d))) = fun a => δ d * (q' d + fsum (fun c => if c = a then 0 else (w * s c a) * X c d)) := by
      funext a
      have : (fun c => if c = a then 0 else w * (ε c * s c a) * (ε c * X c d * δ d)) = fun c => δ d * (if c = a then 0 else (w * s c a) * X c d) := by
        funext c; by_cases h : c = a
        · simp [h]; try grind
        · rw [ite_eq_right h, ite_eq_right h]; have := he c
          have : w * (ε c * s c a) * (ε c * X c d * δ d) = (ε c * ε c) * (δ d * (w * s c a * X c d)) := by grind
          rw [this, he c]; grind
      rw [this, fsum_mul]; grind
    rw [l, r, fsum_mul, fsum_mul, f.t1 d]; grind

/-- The normal form after flips: real parts at least 1 on the source, at least 0 on the target, no pair (−,−) on either side. -/
structure Tn (w v k K : α) (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) (X : Fin n → Fin n → α) : Prop where
  f : Tw w v k K s s' q N q' X
  pos : ∀ a, 1 ≤ q a
  pos' : ∀ d, 0 ≤ q' d
  g : Gd s
  g' : Gd s'
  zc' : ∀ a a', a ≠ a' → q' a = 0 → q' a' = 0 → ∀ b, b ≠ a → s' a b = 1

theorem Tw.Kp (f : Tw w v k K s s' q N q' X) : 0 < K := by have := f.Kk; have := f.kp; grind

/-- Not every real part of the inverse is 0. -/
theorem Tw.ex (f : Tw w v k K s s' q N q' X) (b : Fin n) : ∃ d, q' d ≠ 0 := by
  apply Classical.byContradiction; intro no
  have z := f.h.z b
  rw [fsum_zero _ (fun d => by rw [Classical.byContradiction (fun k => no ⟨d, k⟩)]; grind)] at z
  exact f.qn b (by grind)

theorem Tw.normal (f : Tw w v k K s s' q N q' X) (b : Fin n) : ∃ s s' q N q' X, Tn (n := n) w v k K s s' q N q' X := by
  obtain ⟨d, hd⟩ := f.ex b
  obtain ⟨ε, e1, e2, e3, _⟩ := f.h.flips f.kp (f.qn b)
  obtain ⟨δ, d1, d2, d3, d4⟩ := f.h'.flips f.Kp hd
  have F := f.flip e1 d1
  exact ⟨_, _, _, _, _, _, F, fun a => (F.h.wq a).pos (by have := F.qn a; have := e2 a; grind), d2, e3, d3, d4⟩

/-- A vector with sum 0 against every image of the inverse is 0, and the same for the images of L. -/
theorem Tw.perp (f : Tw w v k K s s' q N q' X) (y : Fin n → α) (h : ∀ d, fsum (fun a => y a * X a d) = 0) (b : Fin n) : y b = 0 := by
  have : fsum (fun d => N d b * fsum (fun a => y a * X a d)) = y b := by
    have e : (fun d => N d b * fsum (fun a => y a * X a d)) = fun d => fsum (fun a => y a * (N d b * X a d)) := by
      funext d; rw [← fsum_mul]; congr 1; funext a; grind
    rw [e, fsum_swap]
    have e : (fun a => fsum (fun d => y a * (N d b * X a d))) = fun a => y a * (if a = b then 1 else 0) := by funext a; rw [fsum_mul, f.i b a]
    rw [e, fsum_single _ b (fun a ha => by rw [ite_eq_right ha]; grind)]; simp; try grind
  rw [← this]; exact fsum_zero _ (fun d => by rw [h d]; grind)

theorem Tw.perp' (f : Tw w v k K s s' q N q' X) (y : Fin n → α) (h : ∀ a, fsum (fun d => y d * N d a) = 0) (b : Fin n) : y b = 0 := by
  have : fsum (fun a => X a b * fsum (fun d => y d * N d a)) = y b := by
    have e : (fun a => X a b * fsum (fun d => y d * N d a)) = fun a => fsum (fun d => y d * (X a b * N d a)) := by
      funext a; rw [← fsum_mul]; congr 1; funext d; grind
    rw [e, fsum_swap]
    have e : (fun d => fsum (fun a => y d * (X a b * N d a))) = fun d => y d * (if d = b then 1 else 0) := by funext d; rw [fsum_mul, f.i' b d]
    rw [e, fsum_single _ b (fun a ha => by rw [ite_eq_right ha]; grind)]; simp; try grind
  rw [← this]; exact fsum_zero _ (fun d => by rw [h d]; grind)

/-- Units split into two sides, oriented inside and (+,+) across: then some real part of the inverse is 0. -/
theorem Tw.no_split (f : Tw w v k K s s' q N q' X) {ε : Fin n → α} (he : ∀ a, ε a * ε a = 1) (hs : ∀ a b, a ≠ b → s a b + s b a = 1 - ε a * ε b) (h : ∀ d, q' d ≠ 0) (b : Fin n) : False := by
  have vn : v ≠ 0 := by have := f.vp.1; intro j; rw [j] at this; grind
  exact ne_of_sq (he b) (f.perp ε (fun d => pull_split (f.px d) (fun j => h d ((nzd _ _ j).resolve_left vn)) he f.h.sg hs) b)

/-- A unit of the target with real part 0 does not have one sign towards everything (first trace: it would be the image of one unit). -/
theorem Tw.zero_two (f : Tw w v k K s s' q N q' X) {o : Fin n} (h : q' o = 0) {c : α} (hc : c * c = 1) (all : ∀ e, e ≠ o → s' o e = c) : False := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have i := f.i' o o; simp only [ite_true] at i
  obtain ⟨a, ha⟩ := fsum_ne _ (by rw [i]; grind : fsum (fun a => X a o * N o a) ≠ 0)
  have nd : X a o ≠ 0 := by intro j; apply ha; simp only [j]; grind
  refine f.xn nd ?_
  have t := f.t1 o
  have l : (fun e => if e = o then 0 else s' o e) = fun e => c * (if e = o then 0 else 1) := by
    funext e; by_cases j : e = o
    · simp [j]; try grind
    · rw [ite_eq_right j, ite_eq_right j, all e j]; grind
  have r : (fun a => q' o + fsum (fun c => if c = a then 0 else (w * s c a) * X c o)) = fun a => c * ind (X a o) := by
    funext a; by_cases j : X a o = 0
    · have i := f.i a a; simp only [ite_true] at i
      obtain ⟨e, he⟩ := fsum_ne _ (by rw [i]; grind : fsum (fun d => N d a * X a d) ≠ 0)
      have ne : X a e ≠ 0 := by intro j; apply he; simp only [j]; grind
      have eo : e ≠ o := fun k => ne (by rw [k]; exact j)
      rw [f.h'.out a o e j ne, all e eo, ind_z j]; grind
    · rw [f.h'.pull a o j, ind_n j]; grind
  have o1 := fsum_split (fun _ : Fin n => (1 : α)) o
  have z : nz (fun a => X a o) = fsum (fun _ : Fin n => (1 : α)) - fsum (fun a => ind (X a o)) := by
    unfold nz; have : (fun a => 1 - ind (X a o)) = fun a => 1 + (-1) * ind (X a o) := by funext a; grind
    rw [this, fsum_add, fsum_mul]; grind
  rw [l, r, fsum_mul, fsum_mul, h] at t
  have cn : c ≠ 0 := ne_of_sq hc
  have := (nzd _ _ (show c * (fsum (fun e => if e = o then 0 else (1 : α)) - fsum (fun a => ind (X a o))) = 0 by grind)).resolve_left cn
  grind

/-- Two real parts of the inverse that are 0: impossible. -/
theorem Tn.zero_uniq (f : Tn w v k K s s' q N q' X) {o o' : Fin n} (h : q' o = 0) (h' : q' o' = 0) : o = o' := by
  apply Classical.byContradiction; intro e
  exact f.f.zero_two h (c := 1) (by grind) (fun b hb => f.zc' o o' e h h' b hb)

/-- Everything has + towards a unit o with real part 0, and no real part of the inverse is larger than K. -/
theorem Tn.at_zero (f : Tn w v k K s s' q N q' X) {o e : Fin n} (h : q' o = 0) (he : e ≠ o) : s' e o = 1 ∧ q' e ≤ K ∧ 1 ≤ q' e := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have ne : q' e ≠ 0 := fun j => he (f.zero_uniq j h)
  have p : 1 ≤ q' e := (f.f.h'.wq e).pos (by have := f.pos' e; grind)
  have w1 := f.f.h'.wt f.f.Kp he; have w2 := f.f.h'.wle f.f.Kp he
  rw [h] at w1 w2
  have g1 := f.f.h'.sg e o he; have g2 := f.f.h'.sg o e (Ne.symm he)
  have r : -(s' e o * s' o e) * (q' e * 0 - s' e o * 0 - s' o e * q' e) = s' e o * (s' o e * s' o e) * q' e := by grind
  rw [r, g2] at w1 w2
  rcases pm g1 with j | j <;> rw [j] at w1 w2
  · exact ⟨j, by grind, p⟩
  · grind

theorem Tn.K_one (f : Tn w v k K s s' q N q' X) {o : Fin n} (h : q' o = 0) : 1 ≤ K := by
  obtain ⟨e, he⟩ := f.f.two o; have := f.at_zero h he; grind

theorem Wh.two : Wh (2 : α) := by
  have := (Wh.one (α := α)).add Wh.one; have e : (1 : α) + 1 = 2 := by grind
  rwa [e] at this

/-- **Some real part is 1:** impossible. -/
theorem Tn.no_one (f : Tn w v k K s s' q N q' X) {a : Fin n} (ha : q a = 1) : False := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have A := f.f.bA f.g' a; have B := f.f.bB a; have Kk := f.f.Kk; have kp := f.f.kp; have Kp := f.f.Kp
  have wr := Wh.nz (fun d => N d a)
  rw [ha] at A B
  have K1 : K < 1 := by
    apply Classical.byContradiction; intro j
    have r2 : nz (fun d => N d a) ≤ 2 := by
      apply Classical.byContradiction; intro h
      have := Wh.two.lt wr (by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ K - 1 by grind) (show 0 ≤ nz (fun d => N d a) - 2 by grind); grind
    have := f.f.r_two a
    have r : nz (fun d => N d a) = 2 := by grind
    rw [r] at B; grind
  have nz' : ∀ d, q' d ≠ 0 := fun d j => by have := f.K_one j; grind
  -- any two units share a row with a, so the signs split the units into two sides
  have wt : ∀ b, a ≠ b → -(s a b * s b a) * (q a * q b - s a b * q b - s b a * q a) = 1 := by
    intro b e; have g := f.g a b e; have hb := f.pos b
    have wl := f.f.h.wle kp (Ne.symm e); have wq := f.f.h.wq b
    have big : q b ≠ 1 → 2 ≤ q b := fun j => by have := (Wh.one (α := α)).lt wq (by grind); grind
    rw [ha] at wl ⊢
    rcases pm (f.f.h.sg a b e) with u | u <;> rcases pm (f.f.h.sg b a (Ne.symm e)) with v | v <;> rw [u, v] at g wl ⊢
    · grind
    · grind
    · by_cases j : q b = 1
      · rw [j]; grind
      · have := big j; grind
    · grind
  have tri : ∀ b c, a ≠ b → a ≠ c → b ≠ c → s b c * s c b = -((s a b * s b a) * (s a c * s c a)) := by
    intro b c e e' e''
    obtain ⟨d, x, y, z⟩ := f.f.h.share kp e e' (by have := wt b e; have := wt c e'; rw [ha] at *; grind)
    exact f.f.h.tri e e' e'' x y z
  let ε : Fin n → α := fun b => if b = a then 1 else -(s a b * s b a)
  refine f.f.no_split (ε := ε) ?_ ?_ nz' a
  · intro b; show (if b = a then 1 else -(s a b * s b a)) * (if b = a then 1 else -(s a b * s b a)) = 1; by_cases h : b = a
    · simp [h]; try grind
    · rw [ite_eq_right h]; have h1 := f.f.h.sg a b (Ne.symm h); have h2 := f.f.h.sg b a h
      have : -(s a b * s b a) * -(s a b * s b a) = (s a b * s a b) * (s b a * s b a) := by grind
      rw [this, h1, h2]; grind
  · have sp : ∀ x y : α, x * x = 1 → y * y = 1 → (1 - x) * (1 - y) = 0 → x + y = 1 + x * y := by
      intro x y _ _ h; grind
    intro b c e
    show _ = 1 - (if b = a then 1 else -(s a b * s b a)) * (if c = a then 1 else -(s a c * s c a))
    rw [sp _ _ (f.f.h.sg b c e) (f.f.h.sg c b (Ne.symm e)) (f.g b c e)]
    by_cases hb : b = a
    · have hc : c ≠ a := fun j => e (by rw [hb, j])
      rw [ite_eq_left hb, ite_eq_right hc, hb]; grind
    · by_cases hc : c = a
      · rw [ite_eq_right hb, ite_eq_left hc, hc]; grind
      · rw [ite_eq_right hb, ite_eq_right hc, tri b c (Ne.symm hb) (Ne.symm hc) e]; grind

end zeros
end AN

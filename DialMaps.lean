-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The dial t on every sign rule, 3 of 4: from maps to the scaled data, and the flips (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after DialData.lean. `SqMap.side`: two traces are kept by a map that keeps squares, that of J_x : y ↦ xy + yx (`tj`; it makes the real parts whole) and that of J_x² (`tf`, OneFamily.lean).
`Side.flips`: the signs that bring one side into the normal form.
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- The trace of y ↦ xy + yx. -/
def tj (s : Fin n → Fin n → α) (x : A α n) : α := tr (fun y => J s x y)

theorem SqMap.tj_eq {L M : A α n → A α n} (H : SqMap s s' L) (K : SqMap s' s M) (ml : ∀ x, M (L x) = x) (lm : ∀ y, L (M y) = y) (x : A α n) : tj s x = tj s' (L x) := by
  have e : tj s x = tr (fun y => M ((fun z => L (J s x z)) y)) := by unfold tj; congr 1; funext y; exact (ml _).symm
  rw [e, tr_comm (T := M) (U := fun z => L (J s x z)) K.add K.smul (fun y z => by rw [J_add, H.add]) (fun c y => by rw [J_smul, H.smul])]
  unfold tj; congr 1; funext y
  rw [H.J_eq, lm]

theorem tj_coord (s : Fin n → Fin n → α) (y : A α n) : tj s y = 2 * y.r + fsum (fun b => 2 * y.r + cross s y b) := by
  unfold tj tr
  have h1 : (J s y one).r = 2 * y.r := by unfold J; rw [mulC_one_right, mulC_one_left]; simp only [AN.add]; grind
  have h2 : (fun b => (J s y (eU b)).v b) = fun b => 2 * y.r + cross s y b := by
    funext b; simp only [J, AN.add, mulC]; rw [cross_eU]; simp [eU, dlS]; grind
  rw [h1, h2]

variable {t : α} {L M : A α n → A α n}

/-- **From a map at the dial t to the scaled data:** signs s/t, real parts (2/t) Re L(e_a), k = 4/t². -/
theorem SqMap.side (H : SqMap s s' L) (K : SqMap s' s M) (ml : ∀ x, M (L x) = x) (lm : ∀ y, L (M y) = y) (ht : t ≠ 0)
    (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) :
    Side (4 * (t⁻¹ * t⁻¹)) (fun a b => s a b * t⁻¹) (fun a b => s' a b * t⁻¹) (fun a => 2 * t⁻¹ * (L (eU a)).r) (fun d a => (L (eU a)).v d) (fun d => 2 * t⁻¹ * (M (eU d)).r) := by
  have h2 := two_ne (α := α)
  have l01 := OrderedRing.zero_lt_one (R := α)
  have ti : t * t⁻¹ = 1 := by grind
  generalize hi : t⁻¹ = i at *
  have tt : t * t * (i * i) = 1 := by have : t * t * (i * i) = (t * i) * (t * i) := by grind
                                      rw [this, ti]; grind
  have sg : ∀ a b, a ≠ b → (s a b * i) * (s a b * i) = 1 := fun a b e => by
    have : (s a b * i) * (s a b * i) = (s a b * s a b) * (i * i) := by grind
    rw [this, hs a b e, tt]
  have len : ∀ a, fsum (fun d => (L (eU a)).v d * (L (eU a)).v d) = 1 + (L (eU a)).r * (L (eU a)).r := fun a => by have := H.r1 h2 a; grind
  have pl : ∀ d a, 2 * i * (L (eU a)).r + fsum (fun c => if c = d then 0 else s' c d * i * (L (eU a)).v c) = i * (2 * (L (eU a)).r + cross s' (L (eU a)) d) := by
    intro d a; unfold cross
    have : (fun c => if c = d then 0 else s' c d * i * (L (eU a)).v c) = fun c => i * ((if c.val = d.val then 0 else s' c d) * (L (eU a)).v c) := by
      funext c; by_cases h : c = d
      · simp [h]; try grind
      · rw [ite_eq_right h, ite_eq_right (fun j => h (Fin.ext j))]; grind
    rw [this, fsum_mul]; grind
  have inn : ∀ d a, (L (eU a)).v d ≠ 0 → 2 * (L (eU a)).r + cross s' (L (eU a)) d = 0 := fun d a h => (nzd _ _ (H.v1 h2 a d)).resolve_left h
  have off : ∀ d a b, (L (eU a)).v d = 0 → (L (eU b)).v d ≠ 0 → 2 * (L (eU a)).r + cross s' (L (eU a)) d = s a b := by
    intro d a b ha hb
    have e : a ≠ b := by intro k; rw [k] at ha; exact hb ha
    have := H.v2 e d; rw [inn d b hb, ha] at this
    have := (nzd _ _ (show (2 * (L (eU a)).r + cross s' (L (eU a)) d - s a b) * (L (eU b)).v d = 0 by grind)).resolve_right hb
    grind
  have ii : ∀ d e, fsum (fun a => (M (eU d)).v a * (L (eU a)).v e) = if e = d then 1 else 0 := by
    intro d e; have := congrArg (fun z => A.v z e) (lm (eU d)); rw [expand H.add H.smul (H.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this
  have ex : ∀ d, ∃ b, (L (eU b)).v d ≠ 0 := by
    intro d; apply Classical.byContradiction; intro no
    have j := ii d d; simp only [ite_true] at j
    rw [fsum_zero _ (fun b => by rw [Classical.byContradiction (fun k => no ⟨b, k⟩)]; grind)] at j; grind
  have p01 : ∀ d a, (i * (2 * (L (eU a)).r + cross s' (L (eU a)) d) = 0 ∧ ind ((L (eU a)).v d) = 0) ∨
      ((i * (2 * (L (eU a)).r + cross s' (L (eU a)) d)) * (i * (2 * (L (eU a)).r + cross s' (L (eU a)) d)) = 1 ∧ ind ((L (eU a)).v d) = 1) := by
    intro d a; by_cases h : (L (eU a)).v d = 0
    · right; obtain ⟨b, hb⟩ := ex d
      have e : a ≠ b := by intro k; rw [k] at h; exact hb h
      rw [off d a b h hb]; exact ⟨by have := sg a b e; grind, ind_z h⟩
    · left; rw [inn d a h]; exact ⟨by grind, ind_n h⟩
  have nn : ∀ a, nz (fun d => (L (eU a)).v d) = fsum (fun _ : Fin n => (1 : α)) - fsum (fun b => ind ((L (eU a)).v b)) := by
    intro a; unfold nz; have : (fun d => 1 - ind ((L (eU a)).v d)) = fun d => 1 + (-1) * ind ((L (eU a)).v d) := by funext d; grind
    rw [this, fsum_add, fsum_mul]; grind
  have un : ∀ a : Fin n, fsum (fun b => if a = b then (0 : α) else 1) = fsum (fun _ : Fin n => (1 : α)) - 1 := by
    intro a; rw [fsum_split (fun _ : Fin n => (1 : α)) a]
    have : (fun b => if a = b then (0 : α) else 1) = fun b => if b = a then 0 else 1 := by
      funext b; by_cases h : b = a
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [this]; grind
  have cu : ∀ a b, 2 * (eU a : A α n).r + cross s (eU a) b = if a = b then 0 else s a b := by
    intro a b; rw [cross_eU]; by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]; simp only [eU]; grind
    · rw [ite_eq_right h, ite_eq_right (fun j => h (Fin.ext j))]; simp only [eU]; grind
  refine ⟨sg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; rw [len a]; grind
  · intro a b e; have := H.r2 e
    generalize fsum (fun d => (L (eU a)).v d * (L (eU b)).v d) = P at *; grind
  · intro d a b e ha hb
    have := H.v2 e d; rw [inn d a ha, inn d b hb] at this
    have : i * (s a b * (L (eU b)).v d + s b a * (L (eU a)).v d) = 0 := by rw [← this]; grind
    grind
  · intro d a h; rw [pl, inn d a h]; grind
  · intro d a b ha hb; rw [pl, off d a b ha hb]; grind
  · -- the second trace
    intro a
    have T := H.tf_eq K ml lm (eU a); rw [tf_coord, tf_coord, len a] at T
    have u1 : fsum (fun k => (eU a : A α n).v k * (eU a : A α n).v k) = 1 := by
      rw [fsum_single _ a (fun i hi => by simp only [eU, dlS, ite_eq_right hi]; grind)]; simp [eU, dlS]; try grind
    have u3 : rr s (eU a : A α n).v = 0 := by
      unfold rr; refine fsum_zero _ (fun d => fsum_zero _ (fun c => ?_))
      by_cases h : c = d
      · simp [h]
      · rw [ite_eq_right h]; by_cases k : c = a
        · have : ¬ d = a := fun j => h (by rw [k, j])
          simp only [eU, dlS, ite_eq_right this]; grind
        · simp only [eU, dlS, ite_eq_right k]; grind
    have u2 : fsum (fun b => (2 * (eU a : A α n).r + cross s (eU a) b) * (2 * (eU a : A α n).r + cross s (eU a) b)) = (t * t) * (fsum (fun _ : Fin n => (1 : α)) - 1) := by
      rw [← un a, ← fsum_mul]; congr 1; funext b; rw [cu]; by_cases h : a = b
      · rw [ite_eq_left h, ite_eq_left h]; grind
      · rw [ite_eq_right h, ite_eq_right h, hs a b h]; grind
    have w2 : fsum (fun b => (2 * (L (eU a)).r + cross s' (L (eU a)) b) * (2 * (L (eU a)).r + cross s' (L (eU a)) b)) = (t * t) * fsum (fun b => ind ((L (eU a)).v b)) := by
      rw [← fsum_mul]; congr 1; funext d
      have back : 2 * (L (eU a)).r + cross s' (L (eU a)) d = t * (i * (2 * (L (eU a)).r + cross s' (L (eU a)) d)) := by
        have : t * (i * (2 * (L (eU a)).r + cross s' (L (eU a)) d)) = (t * i) * (2 * (L (eU a)).r + cross s' (L (eU a)) d) := by grind
        rw [this, ti]; grind
      have P := p01 d a
      generalize i * (2 * (L (eU a)).r + cross s' (L (eU a)) d) = g at back P
      rw [back]
      rcases P with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; grind
      · rw [h2]; have : t * g * (t * g) = t * t * (g * g) := by grind
        rw [this, h1]
    rw [u1, u2, u3, w2] at T
    have r : fsum (fun d => fsum (fun c => if c = d then 0 else s' c d * i * (s' d c * i) * ((L (eU a)).v c * (L (eU a)).v d))) = (i * i) * rr s' (L (eU a)).v := by
      unfold rr; rw [← fsum_mul]; congr 1; funext d; rw [← fsum_mul]; congr 1; funext c; by_cases h : c = d
      · simp [h]; try grind
      · rw [ite_eq_right h, ite_eq_right h]; grind
    rw [r, nn a]
    have z : (eU a : A α n).r = 0 := rfl
    rw [z] at T
    generalize rr s' (L (eU a)).v = G at *
    generalize fsum (fun _ : Fin n => (1 : α)) = n1 at *
    generalize fsum (fun b => ind ((L (eU a)).v b)) = z1 at *
    have : G = t * t * (n1 - 1 - z1) + 4 * ((L (eU a)).r * (L (eU a)).r) := by grind
    rw [this]
    have : i * i * (t * t * (n1 - 1 - z1) + 4 * ((L (eU a)).r * (L (eU a)).r)) = (t * t * (i * i)) * (n1 - 1 - z1) + 4 * (i * i) * ((L (eU a)).r * (L (eU a)).r) := by grind
    rw [this, tt]; grind
  · -- the first trace
    intro a
    have T := H.tj_eq K ml lm (eU a); rw [tj_coord, tj_coord] at T
    have hh := hf_eq h2
    let μ : Fin n → α := fun d => hf * (ind ((L (eU a)).v d) - i * (2 * (L (eU a)).r + cross s' (L (eU a)) d))
    let ν : Fin n → α := fun b => hf * ((if a = b then 0 else 1) - i * (2 * (eU a : A α n).r + cross s (eU a) b))
    have wz : Wh (0 : α) := ⟨0, 0, by grind⟩
    have wμ : ∀ d, Wh (μ d) := by
      intro d; show Wh (hf * (ind ((L (eU a)).v d) - i * (2 * (L (eU a)).r + cross s' (L (eU a)) d)))
      rcases p01 d a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; have : hf * ((0 : α) - 0) = 0 := by grind
        rw [this]; exact wz
      · rw [h2]; rcases pm h1 with j | j <;> rw [j]
        · have : hf * ((1 : α) - 1) = 0 := by grind
          rw [this]; exact wz
        · have : hf * ((1 : α) - -1) = 1 := by grind
          rw [this]; exact Wh.one
    have wν : ∀ b, Wh (ν b) := by
      intro b; show Wh (hf * ((if a = b then 0 else 1) - i * (2 * (eU a : A α n).r + cross s (eU a) b))); rw [cu]
      by_cases h : a = b
      · rw [ite_eq_left h, ite_eq_left h]; have : hf * ((0 : α) - i * 0) = 0 := by grind
        rw [this]; exact wz
      · rw [ite_eq_right h, ite_eq_right h]
        rcases pm (sg a b h) with j | j
        · have : hf * ((1 : α) - i * s a b) = 0 := by grind
          rw [this]; exact wz
        · have : hf * ((1 : α) - i * s a b) = 1 := by grind
          rw [this]; exact Wh.one
    refine ⟨fsum ν - fsum μ, (Wh.fsum wν).sub (Wh.fsum wμ), ?_⟩
    have e1 : 2 * fsum μ = fsum (fun d => ind ((L (eU a)).v d)) - i * fsum (fun d => 2 * (L (eU a)).r + cross s' (L (eU a)) d) := by
      rw [← fsum_mul, ← fsum_mul]
      have : fsum (fun d => ind ((L (eU a)).v d)) - fsum (fun d => i * (2 * (L (eU a)).r + cross s' (L (eU a)) d)) = fsum (fun d => ind ((L (eU a)).v d)) + (-1) * fsum (fun d => i * (2 * (L (eU a)).r + cross s' (L (eU a)) d)) := by grind
      rw [this, ← fsum_mul, ← fsum_add]; congr 1; funext d
      show 2 * (hf * (ind ((L (eU a)).v d) - i * (2 * (L (eU a)).r + cross s' (L (eU a)) d))) = _; grind
    have e2 : 2 * fsum ν = (fsum (fun _ : Fin n => (1 : α)) - 1) - i * fsum (fun b => 2 * (eU a : A α n).r + cross s (eU a) b) := by
      rw [← un a, ← fsum_mul, ← fsum_mul]
      have : fsum (fun b => if a = b then (0 : α) else 1) - fsum (fun b => i * (2 * (eU a : A α n).r + cross s (eU a) b)) = fsum (fun b => if a = b then (0 : α) else 1) + (-1) * fsum (fun b => i * (2 * (eU a : A α n).r + cross s (eU a) b)) := by grind
      rw [this, ← fsum_mul, ← fsum_add]; congr 1; funext d
      show 2 * (hf * ((if a = d then 0 else 1) - i * (2 * (eU a : A α n).r + cross s (eU a) d))) = _; grind
    rw [nn a]
    have z : (eU a : A α n).r = 0 := rfl
    rw [z] at T e2
    generalize fsum μ = m1 at *
    generalize fsum ν = m2 at *
    generalize fsum (fun d => 2 * (L (eU a)).r + cross s' (L (eU a)) d) = A1 at *
    generalize fsum (fun b => 2 * (0 : α) + cross s (eU a) b) = A2 at *
    generalize fsum (fun _ : Fin n => (1 : α)) = n1 at *
    generalize fsum (fun b => ind ((L (eU a)).v b)) = z1 at *
    grind
  · intro a
    have := congrArg A.r (ml (eU a)); rw [expand K.add K.smul (K.map_one h2)] at this; simp only at this
    have z : (eU a : A α n).r = 0 := rfl
    rw [z] at this
    have e : (fun d => (L (eU a)).v d * (2 * i * (M (eU d)).r)) = fun d => 2 * i * ((L (eU a)).v d * (M (eU d)).r) := by funext d; grind
    rw [e, fsum_mul]; generalize fsum (fun d => (L (eU a)).v d * (M (eU d)).r) = G at *
    have : G = -(L (eU a)).r := by grind
    rw [this]; grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- With the signs of the real parts taken out, no pair has both signs −, unless both real parts are 0. -/
theorem Side.good (m : Side k s s' q N q') (kp : 0 < k) {a b : Fin n} (e : a ≠ b) (h : ¬ (q a = 0 ∧ q b = 0)) {x y : α} (ex : x * x = 1) (ey : y * y = 1) (na : 0 ≤ x * q a) (nb : 0 ≤ y * q b) :
    (1 - x * s a b) * (1 - y * s b a) = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have w := m.wt kp e; have sa := m.sg a b e; have sb := m.sg b a (Ne.symm e)
  rcases pm (show (x * s a b) * (x * s a b) = 1 by grind) with u | u
  · rw [u]; grind
  · rcases pm (show (y * s b a) * (y * s b a) = 1 by grind) with v | v
    · rw [v]; grind
    · exfalso; apply h
      have ka : s a b = -x := by grind
      have kb : s b a = -y := by grind
      rw [ka, kb] at w
      have r : -(-x * -y) * (q a * q b - -x * q b - -y * q a) = -((x * q a) * (y * q b) + (x * x) * (y * q b) + (y * y) * (x * q a)) := by grind
      rw [r, ex, ey] at w
      have pr := OrderedRing.mul_nonneg na nb
      have za : x * q a = 0 := by grind
      have zb : y * q b = 0 := by grind
      exact ⟨(nzd _ _ za).resolve_left (ne_of_sq ex), (nzd _ _ zb).resolve_left (ne_of_sq ey)⟩

/-- A unit a' with real part 0 has the same sign towards another such unit a and towards each c with q_c ≠ 0. -/
theorem Side.const (m : Side k s s' q N q') (kp : 0 < k) {a a' c : Fin n} (e : a ≠ a') (h : q a = 0) (h' : q a' = 0) (hc : q c ≠ 0) : s a' c = s a' a := by
  have kn : k ≠ 0 := by intro j; rw [j] at kp; grind
  have ac : a ≠ c := fun j => hc (by rw [← j]; exact h)
  have t := m.two a a' e; rw [h, h'] at t
  have t0 : fsum (fun d => N d a * N d a') = 0 := (nzd _ _ (show k * fsum (fun d => N d a * N d a') = 0 by grind)).resolve_left kn
  have none : ∀ d, N d a * N d a' = 0 := by
    intro d
    have z := fsum_nn_zero _ (fun d => m.nn e d) (by rw [fsum_mul, t0]; grind) d
    have g := m.sg a a' e; have g' := m.sg a' a (Ne.symm e)
    exact (nzd _ _ z).resolve_left (by intro j; have := (nzd _ _ (show s a a' * s a' a = 0 by grind)).resolve_left (ne_of_sq g); exact ne_of_sq g' this)
  have t := m.two a c ac; rw [h] at t
  have : fsum (fun d => N d a * N d c) ≠ 0 := by
    intro j; rw [j] at t; exact hc ((nzd _ _ (show s a c * q c = 0 by grind)).resolve_left (ne_of_sq (m.sg a c ac)))
  obtain ⟨d, hd⟩ := fsum_ne _ this
  have na : N d a ≠ 0 := by intro j; apply hd; simp only [j]; grind
  have nc : N d c ≠ 0 := by intro j; apply hd; simp only [j]; grind
  have na' : N d a' = 0 := (nzd _ _ (none d)).resolve_left na
  rw [← m.out d a' c na' nc, ← m.out d a' a na' na]

open Classical in
/-- The flips of the normal form, for one side. -/
theorem Side.flips (m : Side k s s' q N q') (kp : 0 < k) {b : Fin n} (hb : q b ≠ 0) :
    ∃ ε : Fin n → α, (∀ a, ε a * ε a = 1) ∧ (∀ a, 0 ≤ ε a * q a) ∧ Gd (fun a c => ε a * s a c) ∧
      ∀ a a', a ≠ a' → ε a * q a = 0 → ε a' * q a' = 0 → ∀ c, c ≠ a → ε a * s a c = 1 := by
  have sn1 : ∀ a, q a = 0 → ∀ a', a' ≠ a → q a' = 0 → ∀ c, c ≠ a → s a c = s a b := by
    intro a ha a' e ha' c hc
    have w := m.const kp e ha' ha hb
    by_cases h : q c = 0
    · exact (m.const kp hc h ha hb).symm
    · rw [m.const kp e ha' ha h, w]
  let ε : Fin n → α := fun a => if q a = 0 then (if ∃ a', a' ≠ a ∧ q a' = 0 then s a b else 1) else sn (q a)
  have e1 : ∀ a, q a ≠ 0 → ε a = sn (q a) := fun a h => ite_eq_right h
  have e2 : ∀ a, q a = 0 → ∀ a', a' ≠ a → q a' = 0 → ε a = s a b := fun a h a' e h' => by
    show (if q a = 0 then (if ∃ a', a' ≠ a ∧ q a' = 0 then s a b else 1) else sn (q a)) = _
    rw [ite_eq_left h, ite_eq_left ⟨a', e, h'⟩]
  have sq : ∀ a, ε a * ε a = 1 := by
    intro a; by_cases h : q a = 0
    · show (if q a = 0 then (if ∃ a', a' ≠ a ∧ q a' = 0 then s a b else 1) else sn (q a)) * (if q a = 0 then (if ∃ a', a' ≠ a ∧ q a' = 0 then s a b else 1) else sn (q a)) = 1
      rw [ite_eq_left h]; split
      · exact m.sg a b (fun j => hb (by rw [← j]; exact h))
      · grind
    · rw [e1 a h]; exact sn_sq _
  have nn : ∀ a, 0 ≤ ε a * q a := by
    intro a; by_cases h : q a = 0
    · rw [h]; grind
    · rw [e1 a h]; exact sn_nn _
  have z : ∀ a, ε a * q a = 0 → q a = 0 := fun a h => (nzd _ _ h).resolve_left (ne_of_sq (sq a))
  have one : ∀ a a', a ≠ a' → q a = 0 → q a' = 0 → ∀ c, c ≠ a → ε a * s a c = 1 := by
    intro a a' e h h' c hc
    rw [e2 a h a' (Ne.symm e) h', sn1 a h a' (Ne.symm e) h' c hc]
    exact m.sg a b (fun j => hb (by rw [← j]; exact h))
  refine ⟨ε, sq, nn, ?_, fun a a' e h h' => one a a' e (z a h) (z a' h')⟩
  intro a c e; show (1 - ε a * s a c) * (1 - ε c * s c a) = 0
  by_cases h : q a = 0 ∧ q c = 0
  · rw [one a c e h.1 h.2 c (Ne.symm e)]; grind
  · exact m.good kp e h (sq a) (sq c) (nn a) (nn c)
end zeros
end AN

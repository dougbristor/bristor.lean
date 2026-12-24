-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The sign rules whose square has more symmetry than their product, at every rank n ≥ 5 (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after AllSigns.lean, whose `two_zeros` says what such a rule has to look like. This is the way back:

  * `Fam.map`          four units K with every sign +, joined with + both ways to an antisymmetric rest M, and a renumbering π that reverses M: then
                       L(e_a) = e_a on K,  L(e_b) = 2 − ΣK − e_π(b) on M  keeps every square. The two rules may differ (`Fam` takes s and s')
  * `Fam.not_mul`      and it does not keep products, as soon as M is not empty
  * `every_rank`       at every rank n ≥ 5 there is a sign rule and a linear onto map of it to itself that keeps every square and not every product

Why. Write m for the sum of the coordinates of x on M, and κ for the sum on K. As M is antisymmetric, the M-sum of x² is (2 Re x + κ) m; the 4 of the four units
cancels the (2m)² of the new real part.
-/

namespace AN
section
variable {α : Type} [Lean.Grind.CommRing α] {n : Nat}

/-- Renumbering a sum. -/
theorem fsum_perm (f : Fin n → α) {π ρ : Fin n → Fin n} (pr : ∀ a, ρ (π a) = a) (rp : ∀ a, π (ρ a) = a) : fsum (fun a => f (ρ a)) = fsum f := by
  have e : ∀ a, f (ρ a) = fsum (fun c => (if ρ a = c then 1 else 0) * f c) := fun a => by
    rw [fsum_single _ (ρ a) (fun c hc => by rw [ite_eq_right (Ne.symm hc)]; grind)]; simp; try grind
  rw [funext e, fsum_swap]; congr 1; funext c
  rw [fsum_single _ (π c) (fun a ha => by rw [ite_eq_right (fun k => ha (by rw [← k, rp]))]; grind), pr]; simp; try grind

/-- Four units K, every sign + on and around them; the rest M antisymmetric; π reverses M. ρ is the inverse of π. -/
structure Fam (s s' : Fin n → Fin n → α) (K : Fin n → Bool) (π ρ : Fin n → Fin n) : Prop where
  four : fsum (fun a => if K a then (1 : α) else 0) = 4
  plus : ∀ a b, a ≠ b → (K a = true ∨ K b = true) → s a b = 1
  plus' : ∀ a b, a ≠ b → (K a = true ∨ K b = true) → s' a b = 1
  anti : ∀ b c, b ≠ c → K b = false → K c = false → s b c = -(s c b)
  rev : ∀ b c, b ≠ c → K b = false → K c = false → s' (π b) (π c) = -(s b c)
  kp : ∀ a, K (π a) = K a
  pr : ∀ a, ρ (π a) = a
  rp : ∀ a, π (ρ a) = a

/-- The sums of the coordinates on K and on M. -/
def sumK (K : Fin n → Bool) (v : Fin n → α) : α := fsum (fun a => if K a then v a else 0)
def sumM (K : Fin n → Bool) (v : Fin n → α) : α := fsum (fun a => if K a then 0 else v a)
/-- The part of the cross term that comes from M. -/
def mu (s : Fin n → Fin n → α) (K : Fin n → Bool) (v : Fin n → α) (d : Fin n) : α := fsum (fun a => if a = d ∨ K a = true then 0 else s a d * v a)

/-- e_a ↦ e_a on K, e_b ↦ 2 − ΣK − e_π(b) on M. -/
def famL (K : Fin n → Bool) (ρ : Fin n → Fin n) (x : A α n) : A α n := ⟨x.r + 2 * sumM K x.v, fun d => if K d then x.v d - sumM K x.v else -(x.v (ρ d))⟩

theorem sumK_sumM (K : Fin n → Bool) (v : Fin n → α) : fsum v = sumK K v + sumM K v := by
  unfold sumK sumM; rw [← fsum_add]; congr 1; funext a; by_cases h : K a = true <;> simp [h] <;> grind
theorem cross_K {s : Fin n → Fin n → α} {K : Fin n → Bool} (h : ∀ a b, a ≠ b → (K a = true ∨ K b = true) → s a b = 1) (x : A α n) {d : Fin n} (hd : K d = true) :
    cross s x d = sumK K x.v + sumM K x.v - x.v d := by
  rw [← sumK_sumM]; unfold cross
  have e : (fun a => (if a.val = d.val then 0 else s a d) * x.v a) = fun a => x.v a + (if a = d then -(x.v a) else 0) := by
    funext a
    by_cases q : a = d
    · subst q; simp; try grind
    · rw [ite_eq_right (fun k => q (Fin.ext k)), ite_eq_right q, h a d q (Or.inr hd)]; grind
  rw [e, fsum_add, fsum_single (fun a => if a = d then -(x.v a) else 0) d (fun a ha => ite_eq_right ha)]; simp only [ite_true]; grind
theorem cross_M {s : Fin n → Fin n → α} {K : Fin n → Bool} (h : ∀ a b, a ≠ b → (K a = true ∨ K b = true) → s a b = 1) (x : A α n) {d : Fin n} (hd : K d = false) :
    cross s x d = sumK K x.v + mu s K x.v d := by
  unfold cross sumK mu; rw [← fsum_add]; congr 1; funext a
  by_cases q : a = d
  · subst q; simp [hd]; try grind
  · rw [ite_eq_right (fun k => q (Fin.ext k))]
    by_cases k : K a = true
    · rw [h a d q (Or.inl k)]; simp [k]; try grind
    · simp [k, q]; try grind

variable {s s' : Fin n → Fin n → α} {K : Fin n → Bool} {π ρ : Fin n → Fin n}
theorem Fam.kr (F : Fam s s' K π ρ) (a : Fin n) : K (ρ a) = K a := by have := F.kp (ρ a); rw [F.rp] at this; exact this.symm

/-- M is antisymmetric, so its cross terms add up to 0. -/
theorem Fam.zero (F : Fam s s' K π ρ) (h2 : ∀ z : α, z + z = 0 → z = 0) (v : Fin n → α) : fsum (fun d => if K d then 0 else v d * mu s K v d) = 0 := by
  let t : Fin n → Fin n → α := fun d a => if K d = true ∨ a = d ∨ K a = true then 0 else s a d * (v a * v d)
  have e : (fun d => if K d then 0 else v d * mu s K v d) = fun d => fsum (fun a => t d a) := by
    funext d
    by_cases hd : K d = true
    · simp [hd, t]; exact (fsum_zero _ (fun _ => rfl)).symm
    · simp only [hd]; unfold mu; simp only [Bool.false_eq_true, ite_false]; rw [← fsum_mul]; congr 1; funext a
      by_cases q : a = d ∨ K a = true
      · simp only [t]; rw [ite_eq_left q, ite_eq_left (Or.inr q)]; grind
      · simp only [t]; rw [ite_eq_right q, ite_eq_right (fun k => k.elim hd q)]; grind
  rw [e]; apply h2
  have sw : fsum (fun d => fsum (fun a => t d a)) = fsum (fun d => fsum (fun a => t a d)) := fsum_swap t
  have : fsum (fun d => fsum (fun a => t d a)) + fsum (fun d => fsum (fun a => t a d)) = 0 := by
    rw [← fsum_add]; refine fsum_zero _ (fun d => ?_); rw [← fsum_add]; refine fsum_zero _ (fun a => ?_)
    simp only [t]
    by_cases q : K d = true ∨ a = d ∨ K a = true
    · have q' : K a = true ∨ d = a ∨ K d = true := q.elim (fun q => Or.inr (Or.inr q)) (fun q => q.elim (fun q => Or.inr (Or.inl q.symm)) Or.inl)
      rw [ite_eq_left q, ite_eq_left q']; grind
    · have q' : ¬ (K a = true ∨ d = a ∨ K d = true) := fun k => q (k.elim (fun k => Or.inr (Or.inr k)) (fun k => k.elim (fun k => Or.inr (Or.inl k.symm)) Or.inl))
      have ad : a ≠ d := fun k => q (Or.inr (Or.inl k))
      have ka : K a = false := by cases h : K a with | false => rfl | true => exact absurd (Or.inr (Or.inr h)) q
      have kd : K d = false := by cases h : K d with | false => rfl | true => exact absurd (Or.inl h) q
      rw [ite_eq_right q, ite_eq_right q', F.anti a d ad ka kd]; grind
  rw [← sw] at this; exact this

theorem Fam.sumM_sq (F : Fam s s' K π ρ) (h2 : ∀ z : α, z + z = 0 → z = 0) (x : A α n) : sumM K (mulC s x x).v = (2 * x.r + sumK K x.v) * sumM K x.v := by
  have e : (fun d => if K d then 0 else (mulC s x x).v d) = fun d => (2 * x.r + sumK K x.v) * (if K d then 0 else x.v d) + (if K d then 0 else x.v d * mu s K x.v d) := by
    funext d
    by_cases hd : K d = true
    · simp [hd]; try grind
    · have hd : K d = false := by simpa using hd
      simp only [mulC, cross_M F.plus x hd, hd]; simp; grind
  show fsum _ = _; rw [e, fsum_add, fsum_mul, F.zero h2]; unfold sumM; grind

theorem Fam.sumK_L (F : Fam s s' K π ρ) (x : A α n) : sumK K (famL K ρ x).v = sumK K x.v - 4 * sumM K x.v := by
  have e : (fun d => if K d then (famL K ρ x).v d else 0) = fun d => (if K d then x.v d else 0) + -(sumM K x.v) * (if K d then 1 else 0) := by
    funext d; by_cases hd : K d = true <;> simp [hd, famL] <;> grind
  show fsum _ = _; rw [e, fsum_add, fsum_mul, F.four]; unfold sumK; grind
theorem Fam.sumM_L (F : Fam s s' K π ρ) (x : A α n) : sumM K (famL K ρ x).v = -(sumM K x.v) := by
  have e : (fun d => if K d then 0 else (famL K ρ x).v d) = fun d => -1 * (fun c => if K c then 0 else x.v c) (ρ d) := by
    funext d; simp only [F.kr d]; by_cases hd : K d = true <;> simp [hd, famL] <;> grind
  show fsum _ = _; rw [e, fsum_mul, fsum_perm (fun c => if K c then 0 else x.v c) F.pr F.rp]; unfold sumM; grind
theorem Fam.mu_L (F : Fam s s' K π ρ) (x : A α n) {d : Fin n} (hd : K d = false) : mu s' K (famL K ρ x).v d = mu s K x.v (ρ d) := by
  have e : (fun a => if a = d ∨ K a = true then 0 else s' a d * (famL K ρ x).v a) = fun a => (fun c => if c = ρ d ∨ K c = true then 0 else s c (ρ d) * x.v c) (ρ a) := by
    funext a; simp only [F.kr a]
    by_cases q : a = d
    · subst q; simp
    · have q' : ρ a ≠ ρ d := fun k => q (by rw [← F.rp a, k, F.rp])
      by_cases k : K a = true
      · simp [k]
      · have k : K a = false := by simpa using k
        have r := F.rev (ρ a) (ρ d) q' (by rw [F.kr]; exact k) (by rw [F.kr]; exact hd)
        rw [F.rp, F.rp] at r; rw [ite_eq_right (fun h => h.elim q (by simp [k])), ite_eq_right (fun h => h.elim q' (by simp [k])), r]; simp [famL, k]; try grind
  unfold mu; rw [e, fsum_perm (fun c => if c = ρ d ∨ K c = true then 0 else s c (ρ d) * x.v c) F.pr F.rp]

/-- **The map keeps every square.** -/
theorem Fam.map (F : Fam s s' K π ρ) (h2 : ∀ z : α, z + z = 0 → z = 0) (x : A α n) : famL K ρ (mulC s x x) = mulC s' (famL K ρ x) (famL K ρ x) := by
  apply A.ext'
  · have e : (fun a => (famL K ρ x).v a * (famL K ρ x).v a) = fun a => (((fun c => if K c then 0 else x.v c * x.v c) (ρ a) + (if K a then x.v a * x.v a else 0))
        + (-2 * sumM K x.v) * (if K a then x.v a else 0)) + (sumM K x.v * sumM K x.v) * (if K a then 1 else 0) := by
      funext a; simp only [F.kr a]; by_cases h : K a = true <;> simp [h, famL] <;> grind
    have k : fsum (fun a => x.v a * x.v a) = fsum (fun c => if K c then 0 else x.v c * x.v c) + fsum (fun a => if K a then x.v a * x.v a else 0) := by
      rw [← fsum_add]; congr 1; funext a; by_cases h : K a = true <;> simp [h] <;> grind
    show (mulC s x x).r + 2 * sumM K (mulC s x x).v = (famL K ρ x).r * (famL K ρ x).r - fsum (fun a => (famL K ρ x).v a * (famL K ρ x).v a)
    rw [F.sumM_sq h2, e, fsum_add, fsum_add, fsum_add, fsum_mul, fsum_mul, F.four, fsum_perm (fun c => if K c then 0 else x.v c * x.v c) F.pr F.rp]
    show x.r * x.r - fsum (fun a => x.v a * x.v a) + _ = (x.r + 2 * sumM K x.v) * (x.r + 2 * sumM K x.v) - _
    rw [k]; unfold sumK; grind
  · intro d
    by_cases hd : K d = true
    · have l : (famL K ρ (mulC s x x)).v d = (mulC s x x).v d - sumM K (mulC s x x).v := by simp [famL, hd]
      have l' : (famL K ρ x).v d = x.v d - sumM K x.v := by simp [famL, hd]
      rw [l, F.sumM_sq h2]; simp only [mulC]; rw [cross_K F.plus x hd, cross_K F.plus' _ hd, F.sumK_L, F.sumM_L, l']; simp only [famL]; grind
    · have hd : K d = false := by simpa using hd
      have hr : K (ρ d) = false := by rw [F.kr]; exact hd
      have l : (famL K ρ (mulC s x x)).v d = -((mulC s x x).v (ρ d)) := by simp [famL, hd]
      have l' : (famL K ρ x).v d = -(x.v (ρ d)) := by simp [famL, hd]
      rw [l]; simp only [mulC]; rw [cross_M F.plus x hr, cross_M F.plus' _ hd, F.sumK_L, F.mu_L x hd, l']; simp only [famL]; grind

theorem Fam.symm (F : Fam s s' K π ρ) : Fam s' s K ρ π where
  four := F.four
  plus := F.plus'
  plus' := F.plus
  anti b c e hb hc := by
    have ne : ρ b ≠ ρ c := fun k => e (by rw [← F.rp b, k, F.rp])
    have h1 := F.rev (ρ b) (ρ c) ne (by rw [F.kr]; exact hb) (by rw [F.kr]; exact hc)
    have h2 := F.rev (ρ c) (ρ b) (Ne.symm ne) (by rw [F.kr]; exact hc) (by rw [F.kr]; exact hb)
    have h3 := F.anti (ρ b) (ρ c) ne (by rw [F.kr]; exact hb) (by rw [F.kr]; exact hc)
    rw [F.rp, F.rp] at h1 h2; rw [h1, h2, h3]
  rev b c e hb hc := by
    have ne : ρ b ≠ ρ c := fun k => e (by rw [← F.rp b, k, F.rp])
    have h1 := F.rev (ρ b) (ρ c) ne (by rw [F.kr]; exact hb) (by rw [F.kr]; exact hc)
    rw [F.rp, F.rp] at h1; rw [h1]; grind
  kp a := F.kr a
  pr := F.rp
  rp := F.pr
/-- The map with π in place of ρ undoes it. -/
theorem Fam.back (F : Fam s s' K π ρ) (x : A α n) : famL K π (famL K ρ x) = x := by
  apply A.ext'
  · show (famL K ρ x).r + 2 * sumM K (famL K ρ x).v = x.r; rw [F.sumM_L]; simp only [famL]; grind
  · intro d
    show (if K d then (famL K ρ x).v d - sumM K (famL K ρ x).v else -((famL K ρ x).v (π d))) = x.v d
    rw [F.sumM_L]
    by_cases hd : K d = true
    · simp [hd, famL]; try grind
    · simp [hd, famL, F.kp, F.pr]; try grind

theorem sumM_eU (K : Fin n → Bool) (b : Fin n) : sumM K (eU b : A α n).v = if K b then 0 else 1 := by
  unfold sumM; rw [fsum_single _ b (fun a ha => by simp [eU, dlS, ha])]; simp [eU, dlS]
/-- **It loses a product:** e_b e_a = e_a has real part 0, L(e_b) L(e_a) has real part 1 (a in K, b in M). -/
theorem Fam.not_mul (F : Fam s s' K π ρ) (h1 : (1 : α) ≠ 0) {a b : Fin n} (ha : K a = true) (hb : K b = false) :
    famL K ρ (mulC s (eU b) (eU a)) ≠ mulC s' (famL K ρ (eU b)) (famL K ρ (eU a)) := by
  intro h
  have ab : b ≠ a := by intro k; rw [k, ha] at hb; exact Bool.noConfusion hb
  have p : mulC s (eU b) (eU a) = eU a := by
    rw [mulC_eU, cross_eU, ite_eq_right (fun q => ab (Fin.ext q)), F.plus b a ab (Or.inr ha)]
    apply A.ext'
    · simp only [pl, add, smul, one, eU, dlS, ite_eq_right (Ne.symm ab)]; grind
    · intro m; simp only [pl, add, smul, one, eU, dlS, ite_eq_right (Ne.symm ab)]; grind
  have la : (famL K ρ (eU a : A α n)).r = 0 := by simp only [famL, sumM_eU, ha, ite_true]; simp only [eU]; grind
  have hr := congrArg A.r h
  rw [p, la] at hr; simp only [mulC, la] at hr
  rw [fsum_single _ a (fun d hd => by
    have : (famL K ρ (eU a : A α n)).v d = 0 := by
      by_cases k : K d = true
      · simp only [famL, sumM_eU, ha, k, ite_true]; simp [eU, dlS, hd]; try grind
      · have : ρ d ≠ a := by intro q; have := F.kr d; rw [q, ha] at this; exact k this.symm
        simp only [famL, k]; simp [eU, dlS, this]; try grind
    rw [this]; grind)] at hr
  have x1 : (famL K ρ (eU a : A α n)).v a = 1 := by simp only [famL, sumM_eU, ha, ite_true]; simp [eU, dlS]; try grind
  have x2 : (famL K ρ (eU b : A α n)).v a = -1 := by simp only [famL, sumM_eU, ha, hb, ite_true]; simp [eU, dlS, Ne.symm ab]; try grind
  rw [x1, x2] at hr
  have one : (1 : α) = (famL K ρ (eU b : A α n)).r * 0 - -1 * 1 := by grind
  exact h1 (one.trans hr.symm)
end

section exists_
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- The rule: units 0 … 3 with every sign +, the others ranked among themselves. -/
def s4 (a b : Fin n) : α := if a.val < 4 ∨ b.val < 4 then 1 else if a.val < b.val then 1 else -1
def K4 (a : Fin n) : Bool := decide (a.val < 4)
/-- Turn the order of the others round. -/
def turn4 (a : Fin n) : Fin n := if h : a.val < 4 then a else ⟨n + 3 - a.val, by have := a.isLt; omega⟩
theorem turn4_val (a : Fin n) : (turn4 a).val = if a.val < 4 then a.val else n + 3 - a.val := by
  unfold turn4; by_cases h : a.val < 4 <;> simp [h]
theorem turn4_turn4 (a : Fin n) : turn4 (turn4 a) = a := by
  apply Fin.ext; rw [turn4_val, turn4_val]; have := a.isLt
  by_cases h : a.val < 4
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (by omega)]; omega
theorem s4_big {b c : Fin n} (hb : ¬ b.val < 4) (hc : ¬ c.val < 4) : (s4 b c : α) = if b.val < c.val then 1 else -1 := by
  unfold s4; rw [ite_eq_right (fun k => k.elim hb hc)]
theorem four_of (k : Nat) : rsum (fun j => if decide (j < 4) then (1 : α) else 0) (4 + k) = 4 := by
  induction k with
  | zero => simp only [rsum]; simp; grind
  | succ k ih => rw [show 4 + (k + 1) = (4 + k) + 1 by omega]; simp only [rsum]; rw [ih]; simp; try grind
theorem fam4 (hn : 5 ≤ n) : Fam (s4 : Fin n → Fin n → α) s4 K4 turn4 turn4 where
  four := by
    have : fsum (fun a : Fin n => if K4 a then (1 : α) else 0) = rsum (fun j => if decide (j < 4) then (1 : α) else 0) n := fsum_rsum (fun j => if decide (j < 4) then (1 : α) else 0)
    rw [this]; obtain ⟨k, hk⟩ : ∃ k, n = 4 + k := ⟨n - 4, by omega⟩
    rw [hk]; exact four_of k
  plus a b _ h := by unfold s4; rw [ite_eq_left (by simpa [K4] using h)]
  plus' a b _ h := by unfold s4; rw [ite_eq_left (by simpa [K4] using h)]
  anti b c e hb hc := by
    have hb : ¬ b.val < 4 := by simpa [K4] using hb
    have hc : ¬ c.val < 4 := by simpa [K4] using hc
    have ne : b.val ≠ c.val := fun k => e (Fin.ext k)
    rw [s4_big hb hc, s4_big hc hb]
    by_cases h : b.val < c.val
    · rw [ite_eq_left h, ite_eq_right (show ¬ c.val < b.val by omega)]; grind
    · rw [ite_eq_right h, ite_eq_left (show c.val < b.val by omega)]
  rev b c e hb hc := by
    have hb : ¬ b.val < 4 := by simpa [K4] using hb
    have hc : ¬ c.val < 4 := by simpa [K4] using hc
    have ne : b.val ≠ c.val := fun k => e (Fin.ext k)
    have := b.isLt; have := c.isLt
    have vb : (turn4 b).val = n + 3 - b.val := by rw [turn4_val, ite_eq_right hb]
    have vc : (turn4 c).val = n + 3 - c.val := by rw [turn4_val, ite_eq_right hc]
    rw [s4_big (by omega) (by omega), s4_big hb hc, vb, vc]
    by_cases h : b.val < c.val
    · rw [ite_eq_left h, ite_eq_right (show ¬ n + 3 - b.val < n + 3 - c.val by omega)]
    · rw [ite_eq_right h, ite_eq_left (show n + 3 - b.val < n + 3 - c.val by omega)]; grind
  kp a := by
    unfold K4; rw [turn4_val]; have := a.isLt
    by_cases h : a.val < 4
    · simp [h]
    · rw [ite_eq_right h]; simp [h]; omega
  pr := turn4_turn4
  rp := turn4_turn4

/-- **At every rank n ≥ 5** there is a sign rule with a linear onto map that keeps every square and not every product. -/
theorem every_rank (hn : 5 ≤ n) (h2 : (2 : α) ≠ 0) : ∃ (s : Fin n → Fin n → α) (L : A α n → A α n),
    (∀ a b, s a b = 1 ∨ s a b = -1) ∧ SqMap s s L ∧ ¬ ∀ x y, L (mulC s x y) = mulC s (L x) (L y) := by
  have t2 : ∀ z : α, z + z = 0 → z = 0 := fun z hz => (nzd 2 z (by grind)).resolve_left h2
  have F := fam4 (α := α) hn
  refine ⟨s4, famL K4 turn4, fun a b => ?_, ⟨fun x y => ?_, fun c x => ?_, fun y => ⟨famL K4 turn4 y, F.back y⟩, F.map t2⟩, fun h => ?_⟩
  · unfold s4; by_cases h : a.val < 4 ∨ b.val < 4
    · exact Or.inl (ite_eq_left h)
    · rw [ite_eq_right h]; by_cases h' : a.val < b.val
      · exact Or.inl (ite_eq_left h')
      · exact Or.inr (ite_eq_right h')
  · have m : sumM K4 (add x y).v = sumM K4 x.v + sumM K4 y.v := by
      unfold sumM; rw [← fsum_add]; congr 1; funext a; simp only [add]; by_cases h : K4 a = true <;> simp [h] <;> grind
    apply A.ext'
    · show (add x y).r + 2 * sumM K4 (add x y).v = _; rw [m]; simp only [add, famL]; grind
    · intro d; show (if K4 d then (add x y).v d - sumM K4 (add x y).v else -((add x y).v (turn4 d))) = _
      rw [m]; simp only [add, famL]; by_cases h : K4 d = true <;> simp [h] <;> grind
  · have m : sumM K4 (smul c x).v = c * sumM K4 x.v := by
      unfold sumM; rw [← fsum_mul]; congr 1; funext a; simp only [smul]; by_cases h : K4 a = true <;> simp [h] <;> grind
    apply A.ext'
    · show (smul c x).r + 2 * sumM K4 (smul c x).v = _; rw [m]; simp only [smul, famL]; grind
    · intro d; show (if K4 d then (smul c x).v d - sumM K4 (smul c x).v else -((smul c x).v (turn4 d))) = _
      rw [m]; simp only [smul, famL]; by_cases h : K4 d = true <;> simp [h] <;> grind
  · exact F.not_mul (fun k => Lean.Grind.Field.zero_ne_one (α := α) k.symm) (a := ⟨0, by omega⟩) (b := ⟨4, by omega⟩) (by simp [K4]) (by simp [K4]) (h _ _)
end exists_
end AN

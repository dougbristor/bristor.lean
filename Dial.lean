-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The dial t on every sign rule, 4 of 4: the theorem, at every number of units (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after DialCases.lean and DialMaps.lean. Rules e_a² = −1, e_a e_b = s_ab e_b with s_ab = ±t, any t ≠ 0. L is linear, onto, and keeps squares.

  * `dial`        every Re L(e_a) is 0, or p t² = 4 for the number p of units with Re L(e_a) = 0, and another real part is not 0
  * `dial_zero`   in the first case L is a signed renumbering of the units, and keeps every product
  * `dial_none`   so if p t² ≠ 4 for p = 1, …, n − 1, all real parts are 0
  * `dial_taken`  and every step is taken: if p t² = 4, the rule with every sign + on p + 1 units has a map with a real part that is not 0

So the square of a sign rule can have more symmetry than its product only at t² = 4, 2, 4/3, 1, 4/5, … At t = 1 this is `one_family`; for the ranked rule at t = ±2 the maps are the ring of RingSym.lean.
Which rules, and what the maps are: DialShape.lean.
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

theorem ind_flip {x y : α} (h : x * x = 1) : ind (x * y) = ind y := by
  by_cases j : y = 0
  · rw [j, ind_z rfl, ind_z (by grind)]
  · rw [ind_n j, ind_n (fun w => j ((nzd _ _ w).resolve_left (ne_of_sq h)))]

/-- **The theorem for the scaled data:** all real parts are 0, or exactly k of them are and another one is not. -/
theorem Dat.main (m : Dat k s s' q N q' X) (kp : 0 < k) {b : Fin n} (hb : q b ≠ 0) : fsum (fun a => ind (q a)) = k := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨d, hd⟩ := m.ex hb
  obtain ⟨ε, e1, e2, e3, e4⟩ := m.h.flips kp hb
  obtain ⟨δ, d1, d2, d3, d4⟩ := m.h'.flips kp hd
  have f : Nf k _ _ _ _ _ _ := ⟨m.flip e1 d1, kp, e2, d2, e3, d3, e4, d4⟩
  have cnt : fsum (fun a => ind (ε a * q a)) = fsum (fun a => ind (q a)) := by congr 1; funext a; exact ind_flip (e1 a)
  have hb' : ε b * q b ≠ 0 := fun w => hb ((nzd _ _ w).resolve_left (ne_of_sq (e1 b)))
  rw [← cnt]
  by_cases z : ∃ a, ε a * q a = 0
  · obtain ⟨a, ha⟩ := z
    by_cases y : ∃ a', a ≠ a' ∧ ε a' * q a' = 0
    · obtain ⟨a', e, ha'⟩ := y
      exact f.many_zeros e ha ha' hb'
    · have only : ∀ c, c ≠ a → ε c * q c ≠ 0 := fun c hc w => y ⟨c, Ne.symm hc, w⟩
      rw [f.one_zero ha only hb', fsum_single _ a (fun c hc => ind_n (only c hc)), ind_z ha]
  · exfalso
    have n1 : ∀ a, ε a * q a ≠ 0 := fun a w => z ⟨a, w⟩
    have n2 : ∀ d, δ d * q' d ≠ 0 := fun d w => by obtain ⟨a, _, _, _, h⟩ := f.symm.zcol w; exact n1 a h
    have g1 : ∀ a, 1 ≤ ε a * q a := fun a => (f.m.h.wq a).pos (by have := n1 a; have := e2 a; grind)
    have g2 : ∀ d, 1 ≤ δ d * q' d := fun d => (f.m.h'.wq d).pos (by have := n2 d; have := d2 d; grind)
    by_cases o : ∃ a, ε a * q a = 1
    · obtain ⟨a, ha⟩ := o; exact f.no_one g1 g2 ha
    · refine f.no_two (fun a => ?_) g2 b
      have := (Wh.one (α := α)).lt (f.m.h.wq a) (by have := g1 a; have : ε a * q a ≠ 1 := fun w => o ⟨a, w⟩; grind); grind

variable {t : α} {L : A α n → A α n}

/-- **The dial.** Let t ≠ 0 and let s, s' be rules with s_ab = ±t: e_a² = −1, e_a e_b = s_ab e_b. Let L be linear, onto, from the one to the other, and keep squares. Then every real part
Re L(e_a) is 0, or the number of units with Re L(e_a) = 0 times t² is exactly 4 and some other real part is not 0. At t = 1 that number is 4. -/
theorem dial (ht : t ≠ 0) (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = t * t) (H : SqMap s s' L) :
    (∀ a, (L (eU a)).r = 0) ∨ (fsum (fun a => ind (L (eU a)).r) * (t * t) = 4 ∧ ∃ b, (L (eU b)).r ≠ 0) := by
  have h2 := two_ne (α := α)
  have l01 := OrderedRing.zero_lt_one (R := α)
  by_cases z : ∀ a, (L (eU a)).r = 0
  · exact Or.inl z
  · right; obtain ⟨b, hb⟩ := Classical.not_forall.mp z
    refine ⟨?_, b, hb⟩
    obtain ⟨M, K, ml, lm⟩ := H.inverse h2
    have ti : t * t⁻¹ = 1 := by grind
    have tn : t⁻¹ ≠ 0 := by intro j; rw [j] at ti; grind
    have two_i : 2 * t⁻¹ ≠ 0 := fun j => tn ((nzd _ _ j).resolve_left h2)
    have m : Dat (4 * (t⁻¹ * t⁻¹)) (fun a b => s a b * t⁻¹) (fun a b => s' a b * t⁻¹) (fun a => 2 * t⁻¹ * (L (eU a)).r) (fun d a => (L (eU a)).v d) (fun d => 2 * t⁻¹ * (M (eU d)).r) (fun a d => (M (eU d)).v a) :=
      ⟨H.side K ml lm ht hs, K.side H lm ml ht hs',
        fun a c => by have := congrArg (fun z => A.v z c) (ml (eU a)); rw [expand K.add K.smul (K.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this,
        fun d e => by have := congrArg (fun z => A.v z e) (lm (eU d)); rw [expand H.add H.smul (H.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this⟩
    have kp : 0 < 4 * (t⁻¹ * t⁻¹) := by have := sq_pos tn; grind
    have c := m.main kp (b := b) (fun j => hb ((nzd _ _ j).resolve_left two_i))
    have e : (fun a => ind (2 * t⁻¹ * (L (eU a)).r)) = fun a => ind (L (eU a)).r := by
      funext a; by_cases j : (L (eU a)).r = 0
      · rw [j, ind_z rfl, ind_z (by grind)]
      · rw [ind_n j, ind_n (fun w => j ((nzd _ _ w).resolve_left two_i))]
    rw [e] at c; rw [c]
    have : 4 * (t⁻¹ * t⁻¹) * (t * t) = 4 * ((t * t⁻¹) * (t * t⁻¹)) := by grind
    rw [this, ti]; grind

/-- How many of n numbers are 0: a count p ≤ n, and p = n only if all are. -/
theorem count_zeros : ∀ (n : Nat) (f : Fin n → α), ∃ p : Nat, p ≤ n ∧ fsum (fun a => ind (f a)) = cn p ∧ (p = n → ∀ a, f a = 0) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  intro n; induction n with
  | zero => intro f; exact ⟨0, Nat.le_refl _, by simp only [fsum, cn], fun _ a => a.elim0⟩
  | succ n ih =>
    intro f; obtain ⟨p, le, hp, all⟩ := ih (fun i => f i.castSucc); simp only [fsum]; rw [hp]
    by_cases h : f (Fin.last n) = 0
    · rw [ind_z h]
      refine ⟨p + 1, Nat.succ_le_succ le, by simp only [cn], fun e a => ?_⟩
      by_cases j : a.val < n
      · exact all (Nat.succ.inj e) ⟨a.val, j⟩
      · have : a = Fin.last n := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
        rw [this]; exact h
    · rw [ind_n h]; exact ⟨p, Nat.le_succ_of_le le, by grind, fun e => by omega⟩

/-- **No symmetry between the steps of the dial.** If p t² is not 4 for p = 1, 2, …, n − 1, every map that keeps squares has all real parts 0. -/
theorem dial_none (ht : t ≠ 0) (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = t * t) (H : SqMap s s' L)
    (no : ∀ p : Nat, 1 ≤ p → p < n → cn (α := α) p * (t * t) ≠ 4) (a : Fin n) : (L (eU a)).r = 0 := by
  have h2 := two_ne (α := α)
  rcases dial ht hs hs' H with h | ⟨h, b, hb⟩
  · exact h a
  · exfalso
    obtain ⟨p, le, hp, all⟩ := count_zeros n (fun a => (L (eU a)).r); rw [hp] at h
    have p1 : 1 ≤ p := by
      cases p with
      | zero => simp only [cn] at h; exact absurd (show (2 : α) * 2 = 0 by grind) (fun j => h2 (by rcases nzd _ _ j with w | w <;> exact w))
      | succ p => exact Nat.succ_le_succ (Nat.zero_le _)
    exact no p p1 (Nat.lt_of_le_of_ne le (fun e => hb (all e b))) h

/-- Every sign +, n = p + 1 units, dial t: swap the last unit with (2/t) − Σ e_a. -/
def swapT (t : α) (x : A α (n + 1)) : A α (n + 1) := ⟨x.r + 2 * t⁻¹ * x.v (Fin.last n), fun m => if m = Fin.last n then -(x.v (Fin.last n)) else x.v m - x.v (Fin.last n)⟩

/-- **Every step is taken:** if p t² = 4, the rule with every sign + on p + 1 units has this map, and one real part is not 0. -/
theorem dial_taken (ht : t ≠ 0) (hp : cn (α := α) n * (t * t) = 4) : SqMap (fun _ _ => t) (fun _ _ => t) (swapT (n := n) t) ∧ (swapT t (eU (Fin.last n) : A α (n + 1))).r ≠ 0 := by
  have h2 := two_ne (α := α)
  have ti : t * t⁻¹ = 1 := by grind
  have inv : ∀ y : A α (n + 1), swapT t (swapT t y) = y := by
    intro y; apply A.ext'
    · simp only [swapT, ite_true]; grind
    · intro m; simp only [swapT]; by_cases h : m = Fin.last n
      · rw [ite_eq_left h]; simp only [ite_true]; rw [h]; grind
      · rw [ite_eq_right h, ite_eq_right h]; simp only [ite_true]; grind
  refine ⟨⟨?_, ?_, fun y => ⟨swapT t y, inv y⟩, ?_⟩, ?_⟩
  · intro x y; apply A.ext'
    · simp only [swapT, AN.add]; grind
    · intro m; simp only [swapT, AN.add]; split <;> grind
  · intro c x; apply A.ext'
    · simp only [swapT, AN.smul]; grind
    · intro m; simp only [swapT, AN.smul]; split <;> grind
  · intro x
    have cr : ∀ (z : A α (n + 1)) m, cross (fun _ _ => t) z m = t * (fsum z.v - z.v m) := by
      intro z m; unfold cross; rw [fsum_split z.v m]
      have : (fun a => (if a.val = m.val then 0 else t) * z.v a) = fun a => t * (if a = m then 0 else z.v a) := by
        funext a; by_cases h : a = m
        · simp [h]; try grind
        · rw [ite_eq_right h, ite_eq_right (fun j => h (Fin.ext j))]
      rw [this, fsum_mul]; grind
    have ones : fsum (fun _ : Fin n => (1 : α)) = cn n := by
      have : ∀ n : Nat, fsum (fun _ : Fin n => (1 : α)) = cn n := by
        intro n; induction n with
        | zero => simp only [fsum, cn]
        | succ n ih => simp only [fsum, cn]; rw [ih]
      exact this n
    let l := x.v (Fin.last n)
    let S := fsum (fun i : Fin n => x.v i.castSucc)
    let Z := fsum (fun i : Fin n => x.v i.castSucc * x.v i.castSucc)
    have ne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i j => by have := congrArg Fin.val j; have := i.isLt; simp only [Fin.val_castSucc, Fin.val_last] at *; omega
    have s1 : fsum x.v = S + l := rfl
    have s2 : fsum (swapT t x).v = S - cn n * l - l := by
      show fsum (fun i : Fin n => (swapT t x).v i.castSucc) + (swapT t x).v (Fin.last n) = _
      have : (fun i : Fin n => (swapT t x).v i.castSucc) = fun i => x.v i.castSucc + (-l) * 1 := by funext i; simp only [swapT, ite_eq_right (ne i)]; show x.v i.castSucc - l = _; grind
      rw [this, fsum_add, fsum_mul, ones]; simp only [swapT, ite_true]; show S + -l * cn n + -l = _; grind
    have z1 : fsum (fun a => x.v a * x.v a) = Z + l * l := rfl
    have z2 : fsum (fun a => (swapT t x).v a * (swapT t x).v a) = Z - 2 * l * S + cn n * (l * l) + l * l := by
      show fsum (fun i : Fin n => (swapT t x).v i.castSucc * (swapT t x).v i.castSucc) + (swapT t x).v (Fin.last n) * (swapT t x).v (Fin.last n) = _
      have : (fun i : Fin n => (swapT t x).v i.castSucc * (swapT t x).v i.castSucc) = fun i => x.v i.castSucc * x.v i.castSucc + ((-2 * l) * x.v i.castSucc + (l * l) * 1) := by
        funext i; simp only [swapT, ite_eq_right (ne i)]; show (x.v i.castSucc - l) * (x.v i.castSucc - l) = _; grind
      rw [this, fsum_add, fsum_add, fsum_mul, fsum_mul, ones]; simp only [swapT, ite_true]; show Z + (-2 * l * S + l * l * cn n) + -l * -l = _; grind
    have r2 : (swapT t x).r = x.r + 2 * t⁻¹ * l := rfl
    have k4 : cn n = 4 * (t⁻¹ * t⁻¹) := by
      have : cn (α := α) n * ((t * t⁻¹) * (t * t⁻¹)) = 4 * (t⁻¹ * t⁻¹) := by
        have : cn (α := α) n * ((t * t⁻¹) * (t * t⁻¹)) = (cn n * (t * t)) * (t⁻¹ * t⁻¹) := by grind
        rw [this, hp]
      rw [ti] at this; grind
    have kt : t * cn n = 4 * t⁻¹ := by
      rw [k4]; have : t * (4 * (t⁻¹ * t⁻¹)) = 4 * ((t * t⁻¹) * t⁻¹) := by grind
      rw [this, ti]; grind
    have sqv : ∀ (z : A α (n + 1)) m, (mulC (fun _ _ => t) z z).v m = 2 * (z.r * z.v m) + z.v m * (t * (fsum z.v - z.v m)) := by intro z m; simp only [mulC]; rw [cr]; grind
    have sqr : ∀ z : A α (n + 1), (mulC (fun _ _ => t) z z).r = z.r * z.r - fsum (fun a => z.v a * z.v a) := fun z => rfl
    apply A.ext'
    · show (mulC (fun _ _ => t) x x).r + 2 * t⁻¹ * (mulC (fun _ _ => t) x x).v (Fin.last n) = _
      rw [sqr, sqr, sqv, z1, z2, s1, r2, k4]; show _ = _
      generalize hi : t⁻¹ = i at *
      have : x.v (Fin.last n) = l := rfl
      rw [this]
      have : 2 * i * (2 * (x.r * l) + l * (t * (S + l - l))) = 4 * i * (x.r * l) + 2 * (t * i) * (l * S) := by grind
      rw [this, ti]; grind
    · intro m
      show (if m = Fin.last n then -((mulC (fun _ _ => t) x x).v (Fin.last n)) else (mulC (fun _ _ => t) x x).v m - (mulC (fun _ _ => t) x x).v (Fin.last n)) = _
      rw [sqv (swapT t x) m, sqv, sqv, s1, s2, r2]
      have : x.v (Fin.last n) = l := rfl
      rw [this]
      by_cases h : m = Fin.last n
      · have e : (swapT t x).v m = -l := ite_eq_left h
        rw [ite_eq_left h, e]
        have : t * (S - cn n * l - l - -l) = t * S - (t * cn n) * l := by grind
        rw [this, kt]; grind
      · have e : (swapT t x).v m = x.v m - l := ite_eq_right h
        rw [ite_eq_right h, e]
        have : t * (S - cn n * l - l - (x.v m - l)) = t * S - (t * cn n) * l - t * x.v m := by grind
        rw [this, kt]; grind
  · simp only [swapT, eU, dlS, ite_true]; intro j
    have : 2 * t⁻¹ = 0 := by grind
    have := (nzd _ _ this).resolve_left h2; rw [this] at ti
    have := OrderedRing.zero_lt_one (R := α); grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {t : α} {L : A α n → A α n}

/-- Turning the dial changes a product only by what 1, x and y give. -/
theorem mulC_dial (s : Fin n → Fin n → α) (c : α) (x y : A α n) :
    mulC (fun a b => s a b * c) x y = add (AN.smul c (mulC s x y)) (AN.smul (1 - c) (add (AN.smul (-(x.r * y.r) - fsum (fun a => x.v a * y.v a)) one) (add (AN.smul x.r y) (AN.smul y.r x)))) := by
  have cr : ∀ m, cross (fun a b => s a b * c) x m = c * cross s x m := by
    intro m; unfold cross; rw [← fsum_mul]; congr 1; funext a; split <;> grind
  apply A.ext'
  · simp only [mulC, AN.add, AN.smul, one]; grind
  · intro m; simp only [mulC, AN.add, AN.smul, one]; rw [cr]; grind

/-- **All real parts 0, any dial:** L is a signed renumbering of the units (e_a ↦ ε_a e_π(a), and the signs go along), and it keeps every product. -/
theorem dial_zero (ht : t ≠ 0) (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = t * t) (H : SqMap s s' L) (z : ∀ a, (L (eU a)).r = 0) :
    (∃ (π : Fin n → Fin n) (ε : Fin n → α), (∀ a, ε a * ε a = 1) ∧ (∀ a b, π a = π b → a = b) ∧ (∀ a, L (eU a) = AN.smul (ε a) (eU (π a))) ∧
      ∀ a b, a ≠ b → s' (π a) (π b) = ε a * s a b) ∧
    ∀ x y, L (mulC s x y) = mulC s' (L x) (L y) := by
  have h2 := two_ne (α := α)
  have ti : t * t⁻¹ = 1 := by grind
  have one1 := H.map_one h2
  have re : ∀ x, (L x).r = x.r := by
    intro x; rw [expand H.add H.smul one1]; simp only; rw [fsum_zero _ (fun d => by rw [z d]; grind)]; grind
  have ip : ∀ x y, fsum (fun a => (L x).v a * (L y).v a) = fsum (fun a => x.v a * y.v a) := by
    intro x y
    have j := congrArg A.r (H.J_eq x y); rw [re] at j; simp only [J, AN.add, mulC] at j; rw [re, re] at j
    have c1 : fsum (fun a => y.v a * x.v a) = fsum (fun a => x.v a * y.v a) := by congr 1; funext a; grind
    have c2 : fsum (fun a => (L y).v a * (L x).v a) = fsum (fun a => (L x).v a * (L y).v a) := by congr 1; funext a; grind
    rw [c1, c2] at j
    have : 2 * (fsum (fun a => (L x).v a * (L y).v a) - fsum (fun a => x.v a * y.v a)) = 0 := by grind
    have := (nzd _ _ this).resolve_left h2; grind
  -- what 1, x and y give is carried along
  have rest : ∀ c x y, L (AN.smul (1 - c) (add (AN.smul (-(x.r * y.r) - fsum (fun a => x.v a * y.v a)) one) (add (AN.smul x.r y) (AN.smul y.r x)))) =
      AN.smul (1 - c) (add (AN.smul (-((L x).r * (L y).r) - fsum (fun a => (L x).v a * (L y).v a)) one) (add (AN.smul (L x).r (L y)) (AN.smul (L y).r (L x)))) := by
    intro c x y; rw [H.smul, H.add, H.smul, one1, H.add, H.smul, H.smul, re, re, ip]
  have sg : ∀ {s : Fin n → Fin n → α}, (∀ a b, a ≠ b → s a b * s a b = t * t) → ∀ a b, a ≠ b → s a b * t⁻¹ * (s a b * t⁻¹) = 1 := by
    intro s hs a b e
    have : s a b * t⁻¹ * (s a b * t⁻¹) = (s a b * s a b) * (t⁻¹ * t⁻¹) := by grind
    rw [this, hs a b e]; have : t * t * (t⁻¹ * t⁻¹) = (t * t⁻¹) * (t * t⁻¹) := by grind
    rw [this, ti]; grind
  have G : SqMap (fun a b => s a b * t⁻¹) (fun a b => s' a b * t⁻¹) L := ⟨H.add, H.smul, H.onto, fun x => by
    rw [mulC_dial, mulC_dial, H.add, H.smul, H.sq, rest]⟩
  obtain ⟨⟨π, ε, e1, e2, e3, e4⟩, pr⟩ := all_zero (sg hs) (sg hs') G z
  refine ⟨⟨π, ε, e1, e2, e3, fun a b e => ?_⟩, fun x y => ?_⟩
  · have w := e4 a b e
    have : t * (s' (π a) (π b) * t⁻¹) = t * (ε a * (s a b * t⁻¹)) := by rw [w]
    have l : t * (s' (π a) (π b) * t⁻¹) = (t * t⁻¹) * s' (π a) (π b) := by grind
    have r : t * (ε a * (s a b * t⁻¹)) = (t * t⁻¹) * (ε a * s a b) := by grind
    rw [l, r, ti] at this; grind
  have p := pr x y
  rw [mulC_dial, mulC_dial, H.add, H.smul, rest] at p
  have q : ∀ (c : α) (u v w : A α n), add (AN.smul t⁻¹ u) w = add (AN.smul t⁻¹ v) w → u = v := by
    intro _ u v w h; apply A.ext'
    · have := congrArg A.r h; simp only [AN.add, AN.smul] at this
      have : t * (t⁻¹ * u.r) = t * (t⁻¹ * v.r) := by grind
      have e : ∀ r : α, t * (t⁻¹ * r) = (t * t⁻¹) * r := fun r => by grind
      rw [e, e, ti] at this; grind
    · intro m; have := congrArg (fun z => A.v z m) h; simp only [AN.add, AN.smul] at this
      have : t * (t⁻¹ * u.v m) = t * (t⁻¹ * v.v m) := by grind
      have e : ∀ r : α, t * (t⁻¹ * r) = (t * t⁻¹) * r := fun r => by grind
      rw [e, e, ti] at this; grind
  exact q 0 _ _ _ p
end zeros
end AN

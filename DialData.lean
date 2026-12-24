-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The dial t on every sign rule, 1 of 4: scaled data, flips, columns and rows (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after OneFamily.lean. The rule is e_a² = −1, e_a e_b = s_ab e_b with s_ab = ±t. Dividing by t leaves signs ±1 and one number, k = 4/t² (`Side`, `Dat`). The real parts become
q_a = (2/t)·Re L(e_a), and they are whole numbers (`Side.wq`; whole = a difference of two counts, `Wh`). `Nf` is the form after flips e_a ↦ −e_a: real parts ≥ 0, no pair (−,−).

  * `Side.eqn`     k (t + q)² = q² + k (2 − r), for the sum t and the number r of the entries of an image
  * `Side.many`    r ≥ 1 + k when q ≠ 0;   `Side.single`   q = 0 means one entry ±1
  * `Side.wle`     the rows through two units weigh at most what the rows through one of them weigh;   `Side.share`, `Side.tri`   three units on one row
  * `Dat.split`    units that split into two sides, oriented inside and (+,+) across: every image has the same sum on both sides
-/

set_option linter.unusedSectionVars false

namespace AN
section whole
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
open Lean.Grind

/-- 1 + … + 1, m times. -/
def cn : Nat → α
  | 0 => 0
  | m + 1 => cn m + 1

theorem cn_add (a b : Nat) : cn (α := α) (a + b) = cn a + cn b := by
  induction b with
  | zero => simp only [Nat.add_zero, cn]; grind
  | succ b ih => rw [← Nat.add_assoc]; simp only [cn]; rw [ih]; grind
theorem cn_nn (a : Nat) : 0 ≤ cn (α := α) a := by
  have := OrderedRing.zero_lt_one (R := α)
  induction a with
  | zero => simp only [cn]; grind
  | succ a ih => simp only [cn]; grind

/-- A whole number of the field: a difference of two counts. -/
def Wh (x : α) : Prop := ∃ a b : Nat, x = cn a - cn b

theorem Wh.cn (a : Nat) : Wh (cn (α := α) a) := ⟨a, 0, by simp only [AN.cn]; grind⟩
theorem Wh.one : Wh (1 : α) := ⟨1, 0, by simp only [AN.cn]; grind⟩
theorem Wh.add {x y : α} (h : Wh x) (h' : Wh y) : Wh (x + y) := by
  obtain ⟨a, b, e⟩ := h; obtain ⟨c, d, e'⟩ := h'; exact ⟨a + c, b + d, by rw [cn_add, cn_add, e, e']; grind⟩
theorem Wh.neg {x : α} (h : Wh x) : Wh (-x) := by
  obtain ⟨a, b, e⟩ := h; exact ⟨b, a, by rw [e]; grind⟩
theorem Wh.sub {x y : α} (h : Wh x) (h' : Wh y) : Wh (x - y) := by
  have := h.add h'.neg; have e : x + -y = x - y := by grind
  rwa [e] at this
theorem Wh.pos {x : α} (h : Wh x) (p : 0 < x) : 1 ≤ x := by
  obtain ⟨a, b, e⟩ := h
  have : b < a := by
    apply Classical.byContradiction; intro k
    obtain ⟨c, hc⟩ := Nat.le.dest (Nat.le_of_not_lt k)
    have := cn_nn (α := α) c; rw [← hc, cn_add] at e; grind
  obtain ⟨c, hc⟩ := Nat.le.dest this
  have h1 := cn_nn (α := α) c
  rw [← hc, cn_add, show b.succ = b + 1 from rfl] at e; simp only [AN.cn] at e; grind
/-- Two whole numbers, one below the other, are at least 1 apart. -/
theorem Wh.lt {x y : α} (h : Wh x) (h' : Wh y) (l : x < y) : x + 1 ≤ y := by
  have := (h'.sub h).pos (by grind); grind
theorem Wh.fsum {n : Nat} {f : Fin n → α} (h : ∀ i, Wh (f i)) : Wh (AN.fsum f) := by
  induction n with
  | zero => exact ⟨0, 0, by simp only [AN.fsum, AN.cn]; grind⟩
  | succ n ih => simp only [AN.fsum]; exact (ih (fun i => h _)).add (h _)
theorem Wh.ind (x : α) : Wh (ind x) := by
  rcases ind01 x with h | h <;> rw [h]
  · exact ⟨0, 0, by grind⟩
  · exact Wh.one
theorem Wh.nz {n : Nat} (u : Fin n → α) : Wh (nz u) := Wh.fsum (fun _ => Wh.one.sub (Wh.ind _))
end whole

section data
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- One side of a map at the dial t, scaled so that t is gone: signs s_ab = ±1, q_a = (2/t)·Re L(e_a), k = 4/t², N_da the entries of L(e_a). -/
structure Side (k : α) (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) : Prop where
  sg : ∀ a b, a ≠ b → s a b * s a b = 1
  one : ∀ a, k * fsum (fun d => N d a * N d a) = k + q a * q a
  two : ∀ a b, a ≠ b → k * fsum (fun d => N d a * N d b) = q a * q b - s a b * q b - s b a * q a
  row : ∀ d a b, a ≠ b → N d a ≠ 0 → N d b ≠ 0 → s a b * N d b = -(s b a * N d a)
  pull : ∀ d a, N d a ≠ 0 → q a + fsum (fun c => if c = d then 0 else s' c d * N c a) = 0
  out : ∀ d a b, N d a = 0 → N d b ≠ 0 → q a + fsum (fun c => if c = d then 0 else s' c d * N c a) = s a b
  tf : ∀ a, fsum (fun d => fsum (fun c => if c = d then 0 else s' c d * s' d c * (N c a * N d a))) = nz (fun d => N d a) - 1 + q a * q a
  wh : ∀ a, ∃ m : α, Wh m ∧ q a = nz (fun d => N d a) - 1 - 2 * m
  z : ∀ a, fsum (fun d => N d a * q' d) = -(q a)

/-- L and its inverse. -/
structure Dat (k : α) (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) (X : Fin n → Fin n → α) : Prop where
  h : Side k s s' q N q'
  h' : Side k s' s q' (fun a d => X a d) q
  i : ∀ a c, fsum (fun d => N d a * X c d) = if c = a then 1 else 0
  i' : ∀ d e, fsum (fun a => X a d * N e a) = if e = d then 1 else 0

theorem Dat.symm (m : Dat k s s' q N q' X) : Dat k s' s q' X q N := ⟨m.h', m.h, m.i', m.i⟩

theorem nz_flip {u v : Fin n → α} (h : ∀ d, u d = 0 ↔ v d = 0) : nz u = nz v := by
  unfold nz; congr 1; funext d; by_cases k : v d = 0
  · rw [ind_z k, ind_z ((h d).mpr k)]
  · rw [ind_n k, ind_n (fun j => k ((h d).mp j))]

/-- Flips e_a ↦ ε_a e_a and f_d ↦ δ_d f_d. -/
theorem Side.flip (m : Side k s s' q N q') {ε δ : Fin n → α} (he : ∀ a, ε a * ε a = 1) (hd : ∀ d, δ d * δ d = 1) :
    Side k (fun a b => ε a * s a b) (fun d e => δ d * s' d e) (fun a => ε a * q a) (fun d a => δ d * N d a * ε a) (fun d => δ d * q' d) := by
  have en : ∀ a, ε a ≠ 0 := fun a => ne_of_sq (he a)
  have dn : ∀ d, δ d ≠ 0 := fun d => ne_of_sq (hd d)
  have nN : ∀ d a, δ d * N d a * ε a = 0 ↔ N d a = 0 := fun d a =>
    ⟨fun h => (nzd _ _ ((nzd _ _ h).resolve_right (en a))).resolve_left (dn d), fun h => by rw [h]; grind⟩
  have nzz : ∀ a, nz (fun d => δ d * N d a * ε a) = nz (fun d => N d a) := fun a => nz_flip (fun d => nN d a)
  have pl : ∀ d a, ε a * q a + fsum (fun c => if c = d then 0 else δ c * s' c d * (δ c * N c a * ε a)) = ε a * (q a + fsum (fun c => if c = d then 0 else s' c d * N c a)) := by
    intro d a
    have : (fun c => if c = d then 0 else δ c * s' c d * (δ c * N c a * ε a)) = fun c => ε a * (if c = d then 0 else s' c d * N c a) := by
      funext c; by_cases j : c = d
      · simp [j]; try grind
      · rw [ite_eq_right j, ite_eq_right j]; have h1 := hd c
        have : δ c * s' c d * (δ c * N c a * ε a) = (δ c * δ c) * (ε a * (s' c d * N c a)) := by grind
        rw [this, h1]; grind
    rw [this, fsum_mul]; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b e; have := m.sg a b e; have := he a; grind
  · intro a
    have : (fun d => δ d * N d a * ε a * (δ d * N d a * ε a)) = fun d => N d a * N d a := by
      funext d; have h1 := hd d; have h2 := he a
      have : δ d * N d a * ε a * (δ d * N d a * ε a) = (δ d * δ d) * (ε a * ε a) * (N d a * N d a) := by grind
      rw [this, h1, h2]; grind
    rw [this, m.one a]; have := he a
    have : ε a * q a * (ε a * q a) = (ε a * ε a) * (q a * q a) := by grind
    rw [this, he a]; grind
  · intro a b e
    have : (fun d => δ d * N d a * ε a * (δ d * N d b * ε b)) = fun d => (ε a * ε b) * (N d a * N d b) := by
      funext d; have h1 := hd d
      have : δ d * N d a * ε a * (δ d * N d b * ε b) = (δ d * δ d) * ((ε a * ε b) * (N d a * N d b)) := by grind
      rw [this, h1]; grind
    rw [this, fsum_mul]; have := m.two a b e
    have : k * (ε a * ε b * fsum (fun d => N d a * N d b)) = ε a * ε b * (k * fsum (fun d => N d a * N d b)) := by grind
    rw [this, m.two a b e]; grind
  · intro d a b e ha hb
    have := m.row d a b e (fun h => ha ((nN d a).mpr h)) (fun h => hb ((nN d b).mpr h))
    have : ε a * s a b * (δ d * N d b * ε b) = ε a * δ d * ε b * (s a b * N d b) := by grind
    rw [this, m.row d a b e (fun h => ha ((nN d a).mpr h)) (fun h => hb ((nN d b).mpr h))]; grind
  · intro d a h
    rw [pl, m.pull d a (fun j => h ((nN d a).mpr j))]; grind
  · intro d a b ha hb
    rw [pl, m.out d a b ((nN d a).mp ha) (fun j => hb ((nN d b).mpr j))]
  · intro a
    have : (fun d => fsum (fun c => if c = d then 0 else δ c * s' c d * (δ d * s' d c) * (δ c * N c a * ε a * (δ d * N d a * ε a)))) =
        fun d => fsum (fun c => if c = d then 0 else s' c d * s' d c * (N c a * N d a)) := by
      funext d; congr 1; funext c; by_cases j : c = d
      · simp [j]
      · rw [ite_eq_right j, ite_eq_right j]; have h1 := hd c; have h2 := hd d; have h3 := he a
        have : δ c * s' c d * (δ d * s' d c) * (δ c * N c a * ε a * (δ d * N d a * ε a)) = (δ c * δ c) * (δ d * δ d) * (ε a * ε a) * (s' c d * s' d c * (N c a * N d a)) := by grind
        rw [this, h1, h2, h3]; grind
    rw [this, m.tf a, nzz]
    have : ε a * q a * (ε a * q a) = (ε a * ε a) * (q a * q a) := by grind
    rw [this, he a]; grind
  · intro a; obtain ⟨w, hw, e⟩ := m.wh a; rw [nzz]
    rcases pm (he a) with h | h
    · exact ⟨w, hw, by rw [h]; grind⟩
    · exact ⟨nz (fun d => N d a) - 1 - w, ((Wh.nz _).sub Wh.one).sub hw, by rw [h]; grind⟩
  · intro a
    have : (fun d => δ d * N d a * ε a * (δ d * q' d)) = fun d => ε a * (N d a * q' d) := by
      funext d; have h1 := hd d
      have : δ d * N d a * ε a * (δ d * q' d) = (δ d * δ d) * (ε a * (N d a * q' d)) := by grind
      rw [this, h1]; grind
    rw [this, fsum_mul, m.z a]; grind

theorem Dat.flip (m : Dat k s s' q N q' X) {ε δ : Fin n → α} (he : ∀ a, ε a * ε a = 1) (hd : ∀ d, δ d * δ d = 1) :
    Dat k (fun a b => ε a * s a b) (fun d e => δ d * s' d e) (fun a => ε a * q a) (fun d a => δ d * N d a * ε a) (fun d => δ d * q' d) (fun a d => ε a * X a d * δ d) := by
  refine ⟨m.h.flip he hd, m.h'.flip hd he, ?_, ?_⟩
  · intro a c
    have : (fun d => δ d * N d a * ε a * (ε c * X c d * δ d)) = fun d => (ε a * ε c) * (N d a * X c d) := by
      funext d; have h1 := hd d
      have : δ d * N d a * ε a * (ε c * X c d * δ d) = (δ d * δ d) * ((ε a * ε c) * (N d a * X c d)) := by grind
      rw [this, h1]; grind
    rw [this, fsum_mul, m.i a c]; by_cases h : c = a
    · rw [h]; have := he a; simp; grind
    · rw [ite_eq_right h]; grind
  · intro d e
    have : (fun a => ε a * X a d * δ d * (δ e * N e a * ε a)) = fun a => (δ d * δ e) * (X a d * N e a) := by
      funext a; have h1 := he a
      have : ε a * X a d * δ d * (δ e * N e a * ε a) = (ε a * ε a) * ((δ d * δ e) * (X a d * N e a)) := by grind
      rw [this, h1]; grind
    rw [this, fsum_mul, m.i' d e]; by_cases h : e = d
    · rw [h]; have := hd d; simp; grind
    · rw [ite_eq_right h]; grind
end data
end AN

namespace AN
section columns
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- The pulls on the entries of column a, weighted and summed. -/
theorem Side.wsum (m : Side k s s' q N q') (a : Fin n) (w : Fin n → α) :
    fsum (fun d => fsum (fun c => if c = d then 0 else s' c d * (N c a * (w d * N d a)))) = -(q a * fsum (fun d => w d * N d a)) := by
  have : (fun d => fsum (fun c => if c = d then 0 else s' c d * (N c a * (w d * N d a)))) = fun d => -(q a) * (w d * N d a) := by
    funext d
    have e : fsum (fun c => if c = d then 0 else s' c d * (N c a * (w d * N d a))) = (w d * N d a) * fsum (fun c => if c = d then 0 else s' c d * N c a) := by
      rw [← fsum_mul]; congr 1; funext c; by_cases h : c = d
      · simp [h]; try grind
      · rw [ite_eq_right h, ite_eq_right h]; grind
    rw [e]; by_cases h : N d a = 0
    · rw [h]; grind
    · have := m.pull d a h; grind
  rw [this, fsum_mul]; grind

/-- A double sum over pairs, turned round. -/
theorem fsum_turned (G : Fin n → Fin n → α) : fsum (fun d => fsum (fun c => if c = d then 0 else G d c)) = fsum (fun d => fsum (fun c => if c = d then 0 else G c d)) := by
  rw [fsum_swap]; congr 1; funext i; congr 1; funext j; by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- No pair of units has both signs −. -/
def Gd (s : Fin n → Fin n → α) : Prop := ∀ a b, a ≠ b → (1 - s a b) * (1 - s b a) = 0

/-- **The column equation at the dial k:** k (t + q)² = q² + k (2 − r). -/
theorem Side.eqn (m : Side k s s' q N q') (g : Gd s') (a : Fin n) :
    k * ((fsum (fun d => N d a) + q a) * (fsum (fun d => N d a) + q a)) = q a * q a + k * (2 - nz (fun d => N d a)) := by
  have p := m.wsum a (fun _ => 1); simp only [Semiring.one_mul] at p
  have p' := fsum_turned (fun c d => s' c d * (N c a * N d a)); rw [p] at p'
  have o := fsum_off (fun c d => N c a * N d a); rw [fsum_prod (fun c => N c a) (fun d => N d a)] at o
  have all : fsum (fun d => fsum (fun c => if c = d then 0 else N c a * N d a)) - fsum (fun d => fsum (fun c => if c = d then 0 else s' c d * (N c a * N d a)))
      - fsum (fun d => fsum (fun c => if c = d then 0 else s' d c * (N d a * N c a))) + fsum (fun d => fsum (fun c => if c = d then 0 else s' c d * s' d c * (N c a * N d a))) = 0 := by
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
  rw [o, p, p', m.tf a] at all
  have l := m.one a
  generalize fsum (fun d => N d a) = T at *
  generalize fsum (fun d => N d a * N d a) = Z at *
  generalize nz (fun d => N d a) = r at *
  have e : (T + q a) * (T + q a) = Z + 1 - r := by grind
  rw [e]; grind

/-- 2|xy| ≤ x² + y²: a column with q ≠ 0 has r ≥ 1 + k entries. -/
theorem Side.many (m : Side k s s' q N q') (kp : 0 < k) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) {a : Fin n} (h : q a ≠ 0) : 1 + k ≤ nz (fun d => N d a) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  let u : Fin n → α := fun d => N d a
  let j : Fin n → α := fun d => 1 - ind (u d)
  have o1 := fsum_off (fun c d => (u c * u c) * j d); rw [fsum_prod (fun c => u c * u c) j] at o1
  have o2 := fsum_off (fun c d => j c * (u d * u d)); rw [fsum_prod j (fun d => u d * u d)] at o2
  have dg : (fun d => (u d * u d) * j d) = fun d => u d * u d := by
    funext d; show u d * u d * (1 - ind (u d)) = _; by_cases h : u d = 0
    · rw [h]; grind
    · rw [ind_n h]; grind
  have dg' : (fun d => j d * (u d * u d)) = fun d => u d * u d := by rw [← dg]; funext d; grind
  rw [dg] at o1; rw [dg'] at o2
  have le : fsum (fun d => fsum (fun c => 2 * (if c = d then 0 else s' c d * s' d c * (u c * u d)))) ≤
      fsum (fun d => fsum (fun c => (if c = d then 0 else (u c * u c) * j d) + (if c = d then 0 else j c * (u d * u d)))) := by
    refine fsum_mono (fun d => fsum_mono (fun c => ?_))
    by_cases h : c = d
    · simp [h]; try grind
    · simp only [ite_eq_right h]
      show 2 * (s' c d * s' d c * (u c * u d)) ≤ u c * u c * (1 - ind (u d)) + (1 - ind (u c)) * (u d * u d)
      by_cases hc : u c = 0
      · rw [hc, ind_z rfl]; grind
      · by_cases hd : u d = 0
        · rw [hd, ind_z rfl]; grind
        · rw [ind_n hc, ind_n hd]
          have a := hs' c d h; have b := hs' d c (Ne.symm h)
          have : (u c - s' c d * s' d c * u d) * (u c - s' c d * s' d c * u d) = u c * u c - 2 * (s' c d * s' d c * (u c * u d)) + (s' c d * s' c d) * (s' d c * s' d c) * (u d * u d) := by grind
          rw [a, b] at this
          have := OrderedRing.sq_nonneg (a := u c - s' c d * s' d c * u d); grind
  have e1 : fsum (fun d => fsum (fun c => 2 * (if c = d then 0 else s' c d * s' d c * (u c * u d)))) = 2 * (nz u - 1 + q a * q a) := by
    rw [← m.tf a, ← fsum_mul]; congr 1; funext d; rw [fsum_mul]
  have e2 : fsum (fun d => fsum (fun c => (if c = d then 0 else (u c * u c) * j d) + (if c = d then 0 else j c * (u d * u d)))) =
      fsum (fun d => fsum (fun c => if c = d then 0 else (u c * u c) * j d)) + fsum (fun d => fsum (fun c => if c = d then 0 else j c * (u d * u d))) := by
    rw [← fsum_add]; congr 1; funext d; rw [fsum_add]
  rw [e1, e2, o1, o2] at le
  have : fsum j = nz u := rfl
  rw [this] at le
  have l := m.one a
  have l : k * fsum (fun d => u d * u d) = k + q a * q a := l
  show 1 + k ≤ nz u
  generalize fsum (fun d => u d * u d) = Z at *
  generalize nz u = r at *
  -- r − 1 + q² ≤ (r − 1) Z; times k
  have x : 0 ≤ (r - 1) * Z - (r - 1 + q a * q a) := by grind
  have y := OrderedRing.mul_nonneg (Std.le_of_lt kp) x
  have y : 0 ≤ (r - 1) * (k * Z) - k * (r - 1 + q a * q a) := by grind
  rw [l] at y
  have y : 0 ≤ (r - 1 - k) * (q a * q a) := by grind
  have p := sq_pos h
  apply Classical.byContradiction; intro w
  have := OrderedRing.mul_pos (show 0 < -(r - 1 - k) by grind) p; grind

/-- **Real part 0:** the image is one unit, up to its sign. -/
theorem Side.single (m : Side k s s' q N q') (kp : 0 < k) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) (g : Gd s') {a : Fin n} (h : q a = 0) :
    ∃ d, N d a * N d a = 1 ∧ ∀ e, e ≠ d → N e a = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have e := m.eqn g a; rw [h] at e
  have two : nz (fun d => N d a) ≤ 2 := by
    have a1 := OrderedRing.mul_nonneg (Std.le_of_lt kp) (OrderedRing.sq_nonneg (a := fsum (fun d => N d a) + 0))
    apply Classical.byContradiction; intro w
    have := OrderedRing.mul_pos kp (show 0 < nz (fun d => N d a) - 2 by grind); grind
  have o := m.one a; rw [h] at o
  have o : fsum (fun d => N d a * N d a) = 1 := by
    have : k * (fsum (fun d => N d a * N d a) - 1) = 0 := by grind
    have := (nzd _ _ this).resolve_left (by intro z; rw [z] at kp; grind); grind
  obtain ⟨d, hd⟩ := fsum_ne (fun d => N d a * N d a) (by rw [o]; grind)
  have hd : N d a ≠ 0 := by intro k; simp only [k] at hd; grind
  have rest : ∀ e, e ≠ d → N e a = 0 := by
    intro e he; apply Classical.byContradiction; intro hz
    have third : ∀ c, c ≠ d → c ≠ e → N c a = 0 := by
      intro c c1 c2; apply Classical.byContradiction; intro hc
      have a1 : nz (fun d => N d a) = (1 - ind (N d a)) + fsum (fun k => if k = d then 0 else 1 - ind (N k a)) := fsum_split _ d
      have b := fsum_ge2 (fun k => if k = d then 0 else 1 - ind (N k a)) (fun i => by
        by_cases k : i = d
        · simp [k]; try grind
        · simp only [ite_eq_right k]; rcases ind01 (N i a) with j | j <;> rw [j] <;> grind) (Ne.symm c2)
      simp only [ite_eq_right he, ite_eq_right c1, ind_n hz, ind_n hc] at b
      rw [ind_n hd] at a1; grind
    have i := m.pull d a hd
    rw [fsum_single _ e (fun c hc => by
      by_cases k : c = d
      · simp [k]
      · rw [ite_eq_right k, third c k hc]; grind), ite_eq_right he, h] at i
    have : s' e d ≠ 0 := ne_of_sq (hs' e d he)
    exact hz ((nzd _ _ (show s' e d * N e a = 0 by grind)).resolve_left this)
  exact ⟨d, by rw [fsum_single _ d (fun e he => by rw [rest e he]; grind)] at o; exact o, rest⟩

/-! ### Two units on the rows -/

theorem Side.nn (m : Side k s s' q N q') {a b : Fin n} (e : a ≠ b) (d : Fin n) : 0 ≤ -(s a b * s b a) * (N d a * N d b) := by
  by_cases ha : N d a = 0
  · rw [ha]; grind
  by_cases hb : N d b = 0
  · rw [hb]; grind
  have r := m.row d a b e ha hb; have g := m.sg a b e
  have : -(s a b * s b a) * (N d a * N d b) = N d b * N d b := by
    have : -(s a b * s b a) * (N d a * N d b) = (s a b * N d b) * (-(s b a * N d a)) := by grind
    rw [this, ← r]; grind
  rw [this]; exact sq_nn _

theorem Side.size (m : Side k s s' q N q') {d a b : Fin n} (ha : N d a ≠ 0) (hb : N d b ≠ 0) : N d a * N d a = N d b * N d b := by
  by_cases e : a = b
  · rw [e]
  have r := m.row d a b e ha hb; have g := m.sg a b e; have g' := m.sg b a (Ne.symm e)
  have : (s a b * N d b) * (s a b * N d b) = (s b a * N d a) * (s b a * N d a) := by rw [r]; grind
  have l : (s a b * N d b) * (s a b * N d b) = (s a b * s a b) * (N d b * N d b) := by grind
  have l' : (s b a * N d a) * (s b a * N d a) = (s b a * s b a) * (N d a * N d a) := by grind
  rw [l, l', g, g'] at this; grind

/-- The weight of the rows through a and b: k W = −s_ab s_ba (q_a q_b − s_ab q_b − s_ba q_a). It is ≥ 0. -/
theorem Side.wt (m : Side k s s' q N q') (kp : 0 < k) {a b : Fin n} (e : a ≠ b) : 0 ≤ -(s a b * s b a) * (q a * q b - s a b * q b - s b a * q a) := by
  have w := fsum_nn _ (m.nn e); rw [fsum_mul] at w
  have := OrderedRing.mul_nonneg (Std.le_of_lt kp) w
  have t := m.two a b e; grind

/-- … and at most the weight of all rows through b. -/
theorem Side.wle (m : Side k s s' q N q') (kp : 0 < k) {a b : Fin n} (e : a ≠ b) : -(s a b * s b a) * (q a * q b - s a b * q b - s b a * q a) ≤ k + q b * q b := by
  have w := fsum_mono (f := fun d => -(s a b * s b a) * (N d a * N d b)) (g := fun d => N d b * N d b) (fun d => by
    by_cases ha : N d a = 0
    · rw [ha]; have := sq_nn (N d b); grind
    by_cases hb : N d b = 0
    · rw [hb]; grind
    have r := m.row d a b e ha hb; have g := m.sg a b e
    have : -(s a b * s b a) * (N d a * N d b) = N d b * N d b := by
      have : -(s a b * s b a) * (N d a * N d b) = (s a b * N d b) * (-(s b a * N d a)) := by grind
      rw [this, ← r]; grind
    rw [this]; exact Std.le_refl _)
  rw [fsum_mul] at w
  have := OrderedRing.mul_nonneg (Std.le_of_lt kp) (show 0 ≤ fsum (fun d => N d b * N d b) - -(s a b * s b a) * fsum (fun d => N d a * N d b) by grind)
  rw [← m.two a b e, ← m.one b]
  generalize fsum (fun d => N d a * N d b) = P at *
  generalize fsum (fun d => N d b * N d b) = Z at *
  generalize s a b * s b a = σ at *
  grind

/-- If the rows through a, b and those through a, c weigh more than all rows through a, some row holds a, b and c. -/
theorem Side.share (m : Side k s s' q N q') (kp : 0 < k) {a b c : Fin n} (e : a ≠ b) (e' : a ≠ c)
    (h : k + q a * q a < -(s a b * s b a) * (q a * q b - s a b * q b - s b a * q a) + -(s a c * s c a) * (q a * q c - s a c * q c - s c a * q a)) :
    ∃ d, N d a ≠ 0 ∧ N d b ≠ 0 ∧ N d c ≠ 0 := by
  apply Classical.byContradiction; intro no
  have on : ∀ {b : Fin n}, a ≠ b → ∀ d, N d a ≠ 0 → N d b ≠ 0 → -(s a b * s b a) * (N d a * N d b) = N d a * N d a := by
    intro b e d ha hb
    have r := m.row d a b e ha hb; have g := m.sg a b e
    have : -(s a b * s b a) * (N d a * N d b) = (s a b * N d b) * (-(s b a * N d a)) := by grind
    rw [this, ← r, m.size ha hb]; grind
  have w := fsum_mono (f := fun d => -(s a b * s b a) * (N d a * N d b) + -(s a c * s c a) * (N d a * N d c)) (g := fun d => N d a * N d a) (fun d => by
    have sq := sq_nn (N d a)
    by_cases ha : N d a = 0
    · rw [ha]; grind
    by_cases hb : N d b = 0
    · by_cases hc : N d c = 0
      · rw [hb, hc]; grind
      · rw [on e' d ha hc, hb]; grind
    · have hc : N d c = 0 := Classical.byContradiction (fun hc => no ⟨d, ha, hb, hc⟩)
      rw [on e d ha hb, hc]; grind)
  rw [fsum_add, fsum_mul, fsum_mul] at w
  have x := OrderedRing.mul_nonneg (Std.le_of_lt kp) (show 0 ≤ fsum (fun d => N d a * N d a) - (-(s a b * s b a) * fsum (fun d => N d a * N d b) + -(s a c * s c a) * fsum (fun d => N d a * N d c)) by grind)
  rw [← m.two a b e, ← m.two a c e', ← m.one a] at h
  generalize fsum (fun d => N d a * N d b) = P at *
  generalize fsum (fun d => N d a * N d c) = P' at *
  generalize fsum (fun d => N d a * N d a) = Z at *
  generalize s a b * s b a = σ at *
  generalize s a c * s c a = σ' at *
  grind

/-- On a row the signs multiply: with τ_xy = s_xy s_yx, τ_bc = −τ_ab τ_ac. -/
theorem Side.tri (m : Side k s s' q N q') {a b c d : Fin n} (e : a ≠ b) (e' : a ≠ c) (e'' : b ≠ c) (ha : N d a ≠ 0) (hb : N d b ≠ 0) (hc : N d c ≠ 0) :
    s b c * s c b = -((s a b * s b a) * (s a c * s c a)) := by
  have r1 := m.row d a b e ha hb; have r2 := m.row d a c e' ha hc; have r3 := m.row d b c e'' hb hc
  have g1 := m.sg a b e; have g2 := m.sg a c e'; have g3 := m.sg b c e''
  have b1 : N d b = -(s a b * s b a * N d a) := by
    have : s a b * (s a b * N d b) = -(s a b * s b a * N d a) := by rw [r1]; grind
    have : (s a b * s a b) * N d b = -(s a b * s b a * N d a) := by grind
    rw [g1] at this; grind
  have c1 : N d c = -(s a c * s c a * N d a) := by
    have : s a c * (s a c * N d c) = -(s a c * s c a * N d a) := by rw [r2]; grind
    have : (s a c * s a c) * N d c = -(s a c * s c a * N d a) := by grind
    rw [g2] at this; grind
  have c2 : N d c = -(s b c * s c b * N d b) := by
    have : s b c * (s b c * N d c) = -(s b c * s c b * N d b) := by rw [r3]; grind
    have : (s b c * s b c) * N d c = -(s b c * s c b * N d b) := by grind
    rw [g3] at this; grind
  rw [c1, b1] at c2
  have g4 := m.sg b a (Ne.symm e); 
  have : N d a * (s a c * s c a + (s b c * s c b) * (s a b * s b a)) = 0 := by grind
  have z := (nzd _ _ this).resolve_left ha
  have : (s a b * s b a) * (s a c * s c a + (s b c * s c b) * (s a b * s b a)) = 0 := by rw [z]; grind
  have : (s a b * s b a) * (s a c * s c a) + (s b c * s c b) * ((s a b * s a b) * (s b a * s b a)) = 0 := by grind
  rw [g1, g4] at this; grind
end columns
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- The normal form after flips: real parts ≥ 0, no pair (−,−), and two or more units with real part 0 have + towards everything. -/
structure Nf (k : α) (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) (X : Fin n → Fin n → α) : Prop where
  m : Dat k s s' q N q' X
  kp : 0 < k
  pos : ∀ a, 0 ≤ q a
  pos' : ∀ d, 0 ≤ q' d
  g : Gd s
  g' : Gd s'
  zc : ∀ a a', a ≠ a' → q a = 0 → q a' = 0 → ∀ b, b ≠ a → s a b = 1
  zc' : ∀ a a', a ≠ a' → q' a = 0 → q' a' = 0 → ∀ b, b ≠ a → s' a b = 1

theorem Nf.symm (f : Nf k s s' q N q' X) : Nf k s' s q' X q N := ⟨f.m.symm, f.kp, f.pos', f.pos, f.g', f.g, f.zc', f.zc⟩

theorem Side.wq (m : Side k s s' q N q') (a : Fin n) : Wh (q a) := by
  obtain ⟨w, hw, e⟩ := m.wh a; rw [e]
  have := (((Wh.nz (fun d => N d a)).sub Wh.one).sub hw).sub hw
  have e : nz (fun d => N d a) - 1 - w - w = nz (fun d => N d a) - 1 - 2 * w := by grind
  rwa [e] at this

/-- Not every real part of the inverse is 0, unless all are 0 on this side. -/
theorem Dat.ex (m : Dat k s s' q N q' X) {b : Fin n} (qb : q b ≠ 0) : ∃ d, q' d ≠ 0 := by
  apply Classical.byContradiction; intro no
  have z := m.h.z b
  rw [fsum_zero _ (fun d => by rw [Classical.byContradiction (fun k => no ⟨d, k⟩)]; grind)] at z
  exact qb (by grind)

/-- A unit with real part 0 goes to one unit, and comes back from it alone. -/
theorem Nf.zcol (f : Nf k s s' q N q' X) {a : Fin n} (h : q a = 0) : ∃ d, N d a * N d a = 1 ∧ (∀ e, e ≠ d → N e a = 0) ∧ (∀ c, c ≠ a → X c d = 0) ∧ q' d = 0 := by
  obtain ⟨d, u, v⟩ := f.m.h.single f.kp f.m.h'.sg f.g' h
  have w : ∀ c, c ≠ a → X c d = 0 := by
    intro c hc; have i := f.m.i a c
    rw [fsum_single _ d (fun e he => by rw [v e he]; grind), ite_eq_right hc] at i
    exact (nzd _ _ i).resolve_left (ne_of_sq u)
  refine ⟨d, u, v, w, ?_⟩
  have z := f.m.h'.z d
  rw [fsum_single _ a (fun c hc => by rw [w c hc]; grind), h] at z; grind

/-- Next to a unit a with real part 0, every other real part is 0 or k. -/
theorem Nf.zk (f : Nf k s s' q N q' X) {a b : Fin n} (h : q a = 0) (hb : q b ≠ 0) : q b = k ∧ s b a = 1 ∧ ∃ d, N d a ≠ 0 ∧ N d b ≠ 0 := by
  have e : a ≠ b := fun j => hb (by rw [← j]; exact h)
  obtain ⟨d, u, v, _, _⟩ := f.zcol h
  have t := f.m.h.two a b e
  rw [fsum_single _ d (fun e he => by rw [v e he]; grind), h] at t
  have sab := f.m.h.sg a b e; have sba := f.m.h.sg b a (Ne.symm e)
  have nb : N d b ≠ 0 := by
    intro j; rw [j] at t; exact hb ((nzd _ _ (show s a b * q b = 0 by grind)).resolve_left (ne_of_sq sab))
  have na := ne_of_sq u
  have z := f.m.h.size na nb
  have kp := f.kp; have pb := f.pos b
  have qk : q b = k := by
    have : (k * (N d a * N d b)) * (k * (N d a * N d b)) = (s a b * s a b) * (q b * q b) := by rw [t]; grind
    have : k * k * ((N d a * N d a) * (N d b * N d b)) = (s a b * s a b) * (q b * q b) := by grind
    rw [← z, u, sab] at this
    rcases nzd (q b - k) (q b + k) (by grind) with j | j <;> grind
  refine ⟨qk, ?_, d, na, nb⟩
  have w := f.m.h.wt kp e; rw [h] at w
  have : -(s a b * s b a) * (0 * q b - s a b * q b - s b a * 0) = (s a b * s a b) * (s b a * q b) := by grind
  rw [this, sab] at w
  rcases pm sba with j | j
  · exact j
  · rw [j] at w; grind

/-- With signs: u + v = 1 − yx (0 for one side, 2 across) gives ux + vy = 0. -/
theorem split_alg {x y u v : α} (e1 : x * x = 1) (e2 : y * y = 1) (s1 : u * u = 1) (s2 : v * v = 1) (h : u + v = 1 - y * x) : u * x + v * y = 0 := by
  have h2 := two_ne (α := α)
  rcases pm e1 with rfl | rfl <;> rcases pm e2 with rfl | rfl <;> rcases pm s1 with rfl | rfl <;> rcases pm s2 with rfl | rfl <;> grind

/-- If the units split into two sides (ε = ±1), oriented inside and (+,+) across, each image of the inverse with q'_d ≠ 0 has the same sum on both sides. -/
theorem Dat.split (m : Dat k s s' q N q' X) {ε : Fin n → α} (he : ∀ a, ε a * ε a = 1) (hs : ∀ a b, a ≠ b → s a b + s b a = 1 - ε a * ε b) {d : Fin n} (hd : q' d ≠ 0) :
    fsum (fun a => ε a * X a d) = 0 ∧ fsum (fun a => X a d) * fsum (fun a => X a d) = -(2 * q' d * fsum (fun a => X a d)) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have h2 := two_ne (α := α)
  have dbl : ∀ w : Fin n → α, fsum (fun a => fsum (fun b => if b = a then 0 else (s b a * w a + s a b * w b) * (X b d * X a d))) = -(2 * (q' d * fsum (fun a => w a * X a d))) := by
    intro w
    have e : fsum (fun a => fsum (fun b => if b = a then 0 else (s b a * w a + s a b * w b) * (X b d * X a d))) =
        fsum (fun a => fsum (fun b => if b = a then 0 else s b a * (X b d * (w a * X a d)))) + fsum (fun a => fsum (fun b => if b = a then 0 else s a b * (X a d * (w b * X b d)))) := by
      rw [← fsum_add]; congr 1; funext a; rw [← fsum_add]; congr 1; funext b; by_cases h : b = a
      · simp [h]; try grind
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; grind
    rw [e, fsum_turned (fun b a => s b a * (X b d * (w a * X a d))), m.h'.wsum d w]; grind
  have y : fsum (fun a => ε a * X a d) = 0 := by
    have := dbl ε
    rw [fsum_zero _ (fun a => fsum_zero _ (fun b => by
      by_cases h : b = a
      · simp [h]
      · rw [ite_eq_right h, split_alg (he a) (he b) (m.h.sg b a h) (m.h.sg a b (Ne.symm h)) (hs b a h)]; grind))] at this
    exact (nzd _ _ (show (2 * q' d) * fsum (fun a => ε a * X a d) = 0 by grind)).resolve_left (by intro j; exact hd ((nzd _ _ j).resolve_left h2))
  refine ⟨y, ?_⟩
  have o := dbl (fun _ => 1); simp only [Semiring.one_mul, Semiring.mul_one] at o
  have o1 := fsum_off (fun b a => X b d * X a d); rw [fsum_prod (fun b => X b d) (fun a => X a d)] at o1
  have o2 := fsum_off (fun b a => (ε b * X b d) * (ε a * X a d)); rw [fsum_prod (fun b => ε b * X b d) (fun a => ε a * X a d), y] at o2
  have dg : (fun a => (ε a * X a d) * (ε a * X a d)) = fun a => X a d * X a d := by funext a; have := he a; grind
  rw [dg] at o2
  have e : fsum (fun a => fsum (fun b => if b = a then 0 else (s b a + s a b) * (X b d * X a d))) =
      fsum (fun a => fsum (fun b => if b = a then 0 else X b d * X a d)) + (-1) * fsum (fun a => fsum (fun b => if b = a then 0 else (ε b * X b d) * (ε a * X a d))) := by
    rw [← fsum_mul, ← fsum_add]; congr 1; funext a; rw [← fsum_mul, ← fsum_add]; congr 1; funext b; by_cases h : b = a
    · simp [h]; try grind
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, hs b a h]; grind
  rw [e, o1, o2] at o; grind

end zeros
end AN

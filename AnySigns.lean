-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# Any signs: one closed plane for each non-empty support (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-22 by insights, an AI agent.
Goes after SquareSym.lean. The all-signs remark of "The 2ⁿ − 1 complex planes of the ranked multiplication" (Doug Bristor,
December 2026; its Scope paragraph, corrected by Alejandro Jesús Bermejo Valdés on 20 December 2026), as a theorem: with e_a² = −1 and e_a e_b = s_{ab} e_b for ANY signs s_{ab} = ±1, each non-empty set
of units carries exactly one closed plane span{1, x}, and its direction has integer coefficients, none of them zero on the support.

  * `one_plane_per_support`  the statement, over any field of characteristic 0
  * `mulS_ranked`, `tableS`  the ranked rule is one of these; `mulS` is the rule for the signs s
  * `full_support`           the parity step. No ranks over 𝔽₂: if one coefficient on the support is even, the equations mod 2 make them
                             all even, and half of the solution is a smaller solution
The number of non-empty supports is 2ⁿ − 1: `BN.nonempty_count` in PlaneCount.lean.
-/

namespace AN
section intsys
open Lean.Grind

/-- Σ_{j < m} f j in any commutative ring (used over ℤ and over the field). -/
def rsum {β : Type} [CommRing β] (f : Nat → β) : Nat → β
  | 0 => 0
  | k + 1 => rsum f k + f k

section
variable {β : Type} [CommRing β]
theorem rsum_congr {f g : Nat → β} (m : Nat) (h : ∀ j, j < m → f j = g j) : rsum f m = rsum g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rsum]; rw [ih (fun j hj => h j (by omega)), h m (by omega)]
theorem rsum_lin (a b : β) (f g : Nat → β) (m : Nat) :
    rsum (fun j => a * f j + b * g j) m = a * rsum f m + b * rsum g m := by
  induction m with
  | zero => simp only [rsum]; grind
  | succ m ih => simp only [rsum, ih]; grind
theorem rsum_zero (f : Nat → β) (m : Nat) (h : ∀ j, j < m → f j = 0) : rsum f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rsum]; rw [ih (fun j hj => h j (by omega)), h m (by omega)]; grind
theorem rsum_one (f : Nat → β) (m i : Nat) (hi : i < m) (h : ∀ j, j < m → j ≠ i → f j = 0) : rsum f m = f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [rsum]
    by_cases e : i = m
    · subst e; rw [rsum_zero f i (fun j hj => h j (by omega) (by omega))]; grind
    · rw [ih (by omega) (fun j hj hne => h j (by omega) hne), h m (by omega) (fun q => e q.symm)]; grind
theorem fsum_rsum {n : Nat} (f : Nat → β) : fsum (fun i : Fin n => f i.val) = rsum f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, rsum, Fin.val_castSucc, Fin.val_last, ih]
end

/-- Fewer equations than unknowns: an integer system has a non-zero integer solution. -/
theorem int_solution (m : Nat) : ∀ (k : Nat) (R : Nat → Nat → Int), k < m →
    ∃ y : Nat → Int, (∃ j, j < m ∧ y j ≠ 0) ∧ ∀ i, i < k → rsum (fun j => R i j * y j) m = 0 := by
  induction m with
  | zero => intro k R h; omega
  | succ m ih =>
    intro k R hk
    by_cases hall : ∀ i, i < k → R i m = 0
    · refine ⟨fun j => if j = m then 1 else 0, ⟨m, by omega, by simp⟩, fun i hi => ?_⟩
      apply rsum_zero; intro j hj
      by_cases e : j = m
      · subst e; simp [hall i hi]
      · simp [e]
    · have ⟨q, hq, hp⟩ : ∃ q, q < k ∧ R q m ≠ 0 := by
        apply Classical.byContradiction; intro h; apply hall; intro i hi
        exact Classical.byContradiction fun h' => h ⟨i, hi, h'⟩
      obtain ⟨y, ⟨j0, hj0, hy0⟩, hy⟩ := ih (k - 1)
        (fun i j => R q m * R (if i = q then k - 1 else i) j - R (if i = q then k - 1 else i) m * R q j) (by omega)
      refine ⟨fun j => if j < m then R q m * y j else - rsum (fun j => R q j * y j) m,
        ⟨j0, by omega, by simp [hj0]; exact ⟨hp, hy0⟩⟩, fun i hi => ?_⟩
      have e1 : rsum (fun j => R i j * (if j < m then R q m * y j else - rsum (fun j => R q j * y j) m)) m
          = R q m * rsum (fun j => R i j * y j) m := by
        have := rsum_lin (R q m) 0 (fun j => R i j * y j) (fun _ => 0) m
        rw [show R q m * rsum (fun j => R i j * y j) m = rsum (fun j => R q m * (R i j * y j) + 0 * 0) m by rw [this]; grind]
        apply rsum_congr; intro j hj; simp only [hj, ite_true]; grind
      simp only [rsum]; rw [e1]; simp only [Nat.lt_irrefl, ite_false]
      by_cases e : i = q
      · subst e; grind
      · -- row i survives in the smaller system
        have red : ∀ i', i' < k - 1 → (if i' = q then k - 1 else i') = i →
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

attribute [local instance] Lean.Grind.Ring.intCast

section
variable {α : Type} [Lean.Grind.Field α] [IsCharP α 0]

omit [IsCharP α 0] in
theorem cast_rsum (f : Nat → Int) (m : Nat) : ((rsum f m : Int) : α) = rsum (fun j => (f j : α)) m := by
  induction m with
  | zero => exact Ring.intCast_zero
  | succ m ih => simp only [rsum]; rw [Ring.intCast_add, ih]
theorem cast_ne (z : Int) (h : z ≠ 0) : (z : α) ≠ 0 := by
  intro e; exact h ((IsCharP.intCast_eq_zero_iff (α := α) 0 z).1 e |> fun h => by simpa using h)

/-- An integer system with only the zero solution over ℤ has only the zero solution over a field of characteristic 0. -/
theorem int_kernel (m : Nat) : ∀ (R : Nat → Nat → Int),
    (∀ y : Nat → Int, (∀ i, rsum (fun j => R i j * y j) m = 0) → ∀ j, j < m → y j = 0) →
    ∀ d : Nat → α, (∀ i, rsum (fun j => (R i j : α) * d j) m = 0) → ∀ j, j < m → d j = 0 := by
  induction m with
  | zero => intro R _ d _ j hj; omega
  | succ m ih =>
    intro R hR d hd
    have hex : ∃ q, R q m ≠ 0 := by
      apply Classical.byContradiction; intro h
      have := hR (fun j => if j = m then 1 else 0) (by
        intro i; apply rsum_zero; intro j hj
        by_cases e : j = m
        · subst e; have : R i j = 0 := Classical.byContradiction fun h' => h ⟨i, h'⟩
          simp [this]
        · simp [e]) m (by omega)
      simp at this
    obtain ⟨q, hp⟩ := hex
    have low := ih (fun i j => R q m * R i j - R i m * R q j) (by
      intro y hy j hj
      have := hR (fun j => if j < m then R q m * y j else - rsum (fun j => R q j * y j) m) (by
        intro i
        have e1 : rsum (fun j => R i j * (if j < m then R q m * y j else - rsum (fun j => R q j * y j) m)) m
            = R q m * rsum (fun j => R i j * y j) m := by
          have := rsum_lin (R q m) 0 (fun j => R i j * y j) (fun _ => 0) m
          rw [show R q m * rsum (fun j => R i j * y j) m = rsum (fun j => R q m * (R i j * y j) + 0 * 0) m by rw [this]; grind]
          apply rsum_congr; intro j hj; simp only [hj, ite_true]; grind
        simp only [rsum]; rw [e1]; simp only [Nat.lt_irrefl, ite_false]
        have h := hy i
        rw [show rsum (fun j => (R q m * R i j - R i m * R q j) * y j) m
          = rsum (fun j => R q m * (R i j * y j) + - R i m * (R q j * y j)) m by
            apply rsum_congr; intro j _; grind, rsum_lin] at h
        grind) j (by omega)
      simp only [hj, ite_true] at this
      rcases Int.mul_eq_zero.1 this with h | h
      · exact absurd h hp
      · exact h) d (by
      intro i
      have a := hd i; have b := hd q
      simp only [rsum] at a b
      rw [show rsum (fun j => ((R q m * R i j - R i m * R q j : Int) : α) * d j) m
        = rsum (fun j => (R q m : α) * ((R i j : α) * d j) + -(R i m : α) * ((R q j : α) * d j)) m by
          apply rsum_congr; intro j _
          rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul]; grind, rsum_lin]
      grind)
    intro j hj
    by_cases e : j = m
    · subst e
      have b := hd q
      simp only [rsum] at b
      rw [rsum_zero _ j (fun i hi => by rw [low i hi]; grind)] at b
      have := cast_ne (α := α) _ hp
      grind
    · exact low j (by omega)
end

/-! ### Any signs -/

/-- The system for closure on the support S. Unknowns c_0 … c_{n−1}, Λ. For m in S: Σ_{a ≠ m} s_{am} c_a = Λ. Off S: c_m = 0. -/
def Rs (n : Nat) (s : Nat → Nat → Bool) (S : Nat → Bool) (i j : Nat) : Int :=
  if S i then (if j = n then -1 else if j = i then 0 else if s j i then 1 else -1) else (if j = i then 1 else 0)

theorem even_sum (f g : Nat → Int) (m : Nat) (h : ∀ j, j < m → (f j - g j) % 2 = 0) : (rsum f m - rsum g m) % 2 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rsum]; have := ih (fun j hj => h j (by omega)); have := h m (by omega); omega

/-- **The parity step.** A non-zero integer solution is non-zero at every unit of the support: if one entry there is even, the
equations mod 2 make them all even, and half of the solution is a smaller one. -/
theorem full_support (n : Nat) (s : Nat → Nat → Bool) (S : Nat → Bool) (i0 : Nat) (hi0 : i0 < n) (hS : S i0 = true) :
    ∀ (N : Nat) (y : Nat → Int) (j0 : Nat), j0 ≤ n → y j0 ≠ 0 → (y j0).natAbs ≤ N →
      (∀ i, i < n → rsum (fun j => Rs n s S i j * y j) (n + 1) = 0) → y i0 ≠ 0 := by
  intro N
  induction N with
  | zero => intro y j0 _ h1 h2 _; omega
  | succ N ih =>
    intro y j0 hj0 hne hN hy h0
    have off : ∀ i, i < n → S i = false → y i = 0 := by
      intro i hi hs; have h := hy i hi
      rw [rsum_one _ (n + 1) i (by omega) (by intro j _ hj; simp [Rs, hs, hj])] at h
      simpa [Rs, hs] using h
    -- mod 2 every equation on the support reads (sum of all) − y_i ≡ Λ
    have on : ∀ i, i < n → S i = true → (rsum y n - y i - y n) % 2 = 0 := by
      intro i hi hs; have h := hy i hi
      have e := even_sum (fun j => Rs n s S i j * y j) (fun j => y j - (if j = i then y i else 0)) n (by
        intro j hj
        have : j ≠ n := by omega
        by_cases a : j = i
        · subst a; simp [Rs, hs, this]
        · by_cases b : s j i <;> simp [Rs, hs, this, a, b] <;> omega)
      have d : rsum (fun j => y j - (if j = i then y i else 0)) n = rsum y n - y i := by
        have := rsum_lin 1 (-1) y (fun j => if j = i then y i else 0) n
        rw [rsum_one (fun j => if j = i then y i else 0) n i hi (by intro j _ hj; simp [hj])] at this
        rw [show rsum (fun j => y j - (if j = i then y i else 0)) n
          = rsum (fun j => 1 * y j + -1 * (if j = i then y i else 0)) n by apply rsum_congr; intro j _; grind, this]
        simp; grind
      simp only [rsum] at h
      have hn : Rs n s S i n = -1 := by simp [Rs, hs]
      rw [d] at e; rw [hn] at h; omega
    have evS : ∀ i, i < n → y i % 2 = 0 := by
      intro i hi
      by_cases hs : S i = true
      · have := on i hi hs; have := on i0 hi0 hS; omega
      · have := off i hi (by simpa using hs); omega
    have evsum : (rsum y n - rsum (fun _ => 0) n) % 2 = 0 := even_sum y (fun _ => 0) n (by intro j hj; have := evS j hj; omega)
    rw [rsum_zero (fun _ => (0 : Int)) n (fun _ _ => rfl)] at evsum
    have ev : ∀ j, j ≤ n → y j % 2 = 0 := by
      intro j hj
      by_cases e : j = n
      · have := on i0 hi0 hS; subst e; omega
      · exact evS j (by omega)
    have half : ∀ j, j ≤ n → y j = 2 * (y j / 2) := by intro j hj; have := ev j hj; omega
    refine ih (fun j => y j / 2) j0 hj0 (by have := half j0 hj0; show y j0 / 2 ≠ 0; omega)
      (by have := half j0 hj0; show (y j0 / 2).natAbs ≤ N; omega) ?_ (by show y i0 / 2 = 0; omega)
    intro i hi
    have h := hy i hi
    rw [show rsum (fun j => Rs n s S i j * y j) (n + 1) = rsum (fun j => 2 * (Rs n s S i j * (y j / 2)) + 0 * 0) (n + 1) by
      apply rsum_congr; intro j hj
      show Rs n s S i j * y j = _
      rw [show Rs n s S i j * y j = Rs n s S i j * (2 * (y j / 2)) by rw [← half j (by omega)]]; grind,
      rsum_lin 2 0 _ (fun _ => 0)] at h
    omega

end intsys
end AN
namespace AN
section anysigns
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

section
variable {α : Type} [CommRing α] {n : Nat}

/-- The basis vector e_{i+1}, over any commutative ring. -/
def dlS (i : Fin n) : Fin n → α := fun j => if j = i then 1 else 0

/-- ±1 from a Boolean. -/
def sb (b : Bool) : α := if b then 1 else -1

/-- The product with any signs: e_a² = −1, e_a e_b = s_{ab} e_b for a ≠ b (units numbered 0 … n−1 here). -/
def mulS (s : Nat → Nat → Bool) (x y : A α n) : A α n :=
  ⟨x.r * y.r - fsum (fun a => x.v a * y.v a),
   fun m => x.r * y.v m + x.v m * y.r + y.v m * fsum (fun a => (if a.val = m.val then 0 else sb (s a.val m.val)) * x.v a)⟩

/-- The ranked rule is the choice "+ exactly when b ranks higher". -/
theorem mulS_ranked (x y : A α n) : mulS (fun a b => decide (a < b)) x y = mul x y := by
  refine A.ext' (show _ = _ from rfl) (fun m => ?_)
  have : (fun a : Fin n => (if a.val = m.val then (0 : α) else sb (decide (a.val < m.val))) * x.v a) = fun a => sg a m * x.v a := by
    funext a; unfold sg sb
    rcases Nat.lt_trichotomy a.val m.val with h | h | h
    · have : a.val ≠ m.val := by omega
      simp [h, this]
    · simp [h]
    · have h1 : a.val ≠ m.val := by omega
      have h2 : ¬ a.val < m.val := by omega
      simp [h, h1, h2]
  simp only [mulS, mul, this]

/-- The table of `mulS` is the rule. -/
theorem tableS (s : Nat → Nat → Bool) (a b : Fin n) : mulS s (⟨0, dlS a⟩ : A α n) ⟨0, dlS b⟩ =
    if a = b then ⟨-1, fun _ => 0⟩ else ⟨0, fun m => sb (s a.val b.val) * dlS b m⟩ := by
  have s1 : ∀ m : Fin n, fsum (fun q : Fin n => (if q.val = m.val then (0 : α) else sb (s q.val m.val)) * dlS a q)
      = if a.val = m.val then 0 else sb (s a.val m.val) := by
    intro m; rw [fsum_single _ a (by intro i hi; simp [dlS, hi]; try grind)]; simp [dlS]; try grind
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl]; apply A.ext'
    · simp only [mulS]; rw [fsum_single _ a (by intro i hi; simp [dlS, hi]; try grind)]; simp [dlS]; grind
    · intro m; simp only [mulS, s1]
      by_cases hm : m = a
      · subst hm; simp; grind
      · simp [dlS, hm]; grind
  · rw [ite_eq_right h]; apply A.ext'
    · simp only [mulS]; rw [fsum_zero _ (by
        intro i; by_cases hi : i = a
        · subst hi; simp [dlS, h]; try grind
        · simp [dlS, hi]; try grind)]; grind
    · intro m; simp only [mulS, s1]
      by_cases hm : m = b
      · subst hm
        have : a.val ≠ m.val := fun e => h (Fin.ext e)
        simp [this]; grind
      · simp [dlS, hm]; grind

/-- span{1, x} is closed: x² = p·1 + q·x. -/
def closedS (s : Nat → Nat → Bool) (x : A α n) : Prop := ∃ p q, mulS s x x = add (smul p one) (smul q x)
end

section
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- Closed ⟺ Σ_{a ≠ m} s_{am} c_a is the same number Λ at every m in the support. The real part does not matter. -/
theorem closedS_iff (s : Nat → Nat → Bool) (x : A α n) : closedS s x ↔ ∃ Λ : α, ∀ m, x.v m ≠ 0 →
    fsum (fun a => (if a.val = m.val then 0 else sb (s a.val m.val)) * x.v a) = Λ := by
  constructor
  · rintro ⟨p, q, h⟩
    refine ⟨q - 2 * x.r, fun m hm => ?_⟩
    have := congrArg (fun y => A.v y m) h
    simp only [mulS, add, smul, one] at this; grind
  · rintro ⟨Λ, h⟩
    refine ⟨x.r * x.r - fsum (fun a => x.v a * x.v a) - (Λ + 2 * x.r) * x.r, Λ + 2 * x.r, ?_⟩
    apply A.ext'
    · simp only [mulS, add, smul, one]; grind
    · intro m; simp only [mulS, add, smul, one]
      by_cases hm : x.v m = 0
      · rw [hm]; grind
      · rw [h m hm]; grind

/-- The coefficients of x and Λ, as one row of n + 1 unknowns. -/
def unk (x : A α n) (Λ : α) (j : Nat) : α := if h : j < n then x.v ⟨j, h⟩ else Λ

omit [Lean.Grind.Field α] in
theorem unk_lt (x : A α n) (Λ : α) (i : Fin n) : unk x Λ i.val = x.v i := by simp [unk, i.isLt]

theorem Rs_row (s : Nat → Nat → Bool) (S : Nat → Bool) (x : A α n) (Λ : α) (i : Fin n) (hs : S i.val = true) :
    rsum (fun j => (Rs n s S i.val j : α) * unk x Λ j) (n + 1)
      = fsum (fun a => (if a.val = i.val then 0 else sb (s a.val i.val)) * x.v a) - Λ := by
  have e : fsum (fun a : Fin n => (if a.val = i.val then 0 else sb (s a.val i.val)) * x.v a)
      = rsum (fun j => (if j = i.val then (0 : α) else sb (s j i.val)) * unk x Λ j) n := by
    rw [← fsum_rsum]; congr 1; funext a; rw [unk_lt]
  rw [e]; simp only [rsum]
  rw [show unk x Λ n = Λ by simp [unk], show Rs n s S i.val n = -1 by simp [Rs, hs]]
  rw [rsum_congr (g := fun j => (if j = i.val then (0 : α) else sb (s j i.val)) * unk x Λ j) n (by
    intro j hj
    have hj' : j ≠ n := by omega
    by_cases a : j = i.val
    · have : i.val ≠ n := by omega
      simp [Rs, hs, a, this, Ring.intCast_zero]
    · by_cases b : s j i.val
      · simp [Rs, hs, hj', a, b, sb, Ring.intCast_one]
      · simp [Rs, hs, hj', a, b, sb, Ring.intCast_neg, Ring.intCast_one])]
  rw [Ring.intCast_neg, Ring.intCast_one]; grind

theorem Rs_off (s : Nat → Nat → Bool) (S : Nat → Bool) (d : Nat → α) (i : Nat) (hi : i < n) (hs : S i = false) :
    rsum (fun j => (Rs n s S i j : α) * d j) (n + 1) = d i := by
  rw [rsum_one _ (n + 1) i (by omega) (by intro j _ hj; simp [Rs, hs, hj, Ring.intCast_zero]; try grind)]
  simp [Rs, hs, Ring.intCast_one]; try grind

/-- **Any signs: exactly one plane for each non-empty support** (characteristic 0). For every choice of the signs s and every
non-empty set S of units there is an integer vector u, non-zero exactly on S, such that the closed x with support S are exactly
those whose vector part is a non-zero multiple of u. So there are 2ⁿ − 1 closed planes, one per non-empty S (`BN.nonempty_count`). -/
theorem one_plane_per_support [IsCharP α 0] (s : Nat → Nat → Bool) (S : Nat → Bool) (hS : ∃ i, i < n ∧ S i = true) :
    ∃ u : Fin n → Int, (∀ m, u m ≠ 0 ↔ S m.val = true) ∧
      ∀ x : A α n, (∀ m, x.v m ≠ 0 ↔ S m.val = true) → (closedS s x ↔ ∃ κ : α, κ ≠ 0 ∧ ∀ m, x.v m = κ * (u m : α)) := by
  obtain ⟨i0, hi0, hSi⟩ := hS
  obtain ⟨y, ⟨j0, hj0, hne⟩, hy⟩ := int_solution (n + 1) n (Rs n s S) (by omega)
  have full : ∀ i, i < n → S i = true → y i ≠ 0 := fun i hi hs =>
    full_support n s S i hi hs _ y j0 (by omega) hne (Nat.le_refl _) hy
  have off : ∀ i, i < n → S i = false → y i = 0 := by
    intro i hi hs; have h := hy i hi
    rw [rsum_one _ (n + 1) i (by omega) (by intro j _ hj; simp [Rs, hs, hj])] at h
    simpa [Rs, hs] using h
  -- y over the field solves the same system
  have hyc : ∀ i, i < n → rsum (fun j => (Rs n s S i j : α) * (y j : α)) (n + 1) = 0 := by
    intro i hi
    have := congrArg (fun z : Int => (z : α)) (hy i hi)
    simp only [cast_rsum, Ring.intCast_mul, Ring.intCast_zero] at this; exact this
  have cy0 : (y i0 : α) ≠ 0 := cast_ne _ (full i0 hi0 hSi)
  refine ⟨fun m => y m.val, fun m => ⟨fun h => ?_, full m.val m.isLt⟩, fun x hx => ⟨fun hc => ?_, ?_⟩⟩
  · cases e : S m.val
    · exact absurd (off m.val m.isLt e) h
    · rfl
  · obtain ⟨Λ, hΛ⟩ := (closedS_iff s x).1 hc
    have hd : ∀ i, i < n → rsum (fun j => (Rs n s S i j : α) * unk x Λ j) (n + 1) = 0 := by
      intro i hi
      cases e : S i
      · rw [Rs_off s S _ i hi e, unk_lt x Λ ⟨i, hi⟩]
        exact Classical.byContradiction fun h => by have := (hx ⟨i, hi⟩).1 h; simp [e] at this
      · rw [Rs_row s S x Λ ⟨i, hi⟩ e, hΛ ⟨i, hi⟩ ((hx ⟨i, hi⟩).2 e)]; grind
    -- d = y_{i0}·c − c_{i0}·y solves the system and vanishes at i0, so it is 0
    have ker := int_kernel (α := α) (n + 1) (fun i j => if i < n then Rs n s S i j else if j = i0 then 1 else 0) (by
      intro z hz j hj
      apply Classical.byContradiction; intro hzj
      have hz0 : z i0 = 0 := by
        have := hz n
        simp only [Nat.lt_irrefl, ite_false] at this
        rw [rsum_one _ (n + 1) i0 (by omega) (by intro j _ h; simp [h])] at this
        simpa using this
      exact full_support n s S i0 hi0 hSi _ z j (by omega) hzj (Nat.le_refl _)
        (fun i hi => by have := hz i; simpa only [hi, ite_true] using this) hz0)
      (fun j => (y i0 : α) * unk x Λ j + -(unk x Λ i0) * (y j : α)) (by
      intro i
      by_cases hi : i < n
      · simp only [hi, ite_true]
        rw [rsum_congr (g := fun j => (y i0 : α) * ((Rs n s S i j : α) * unk x Λ j) + -(unk x Λ i0) * ((Rs n s S i j : α) * (y j : α)))
          (n + 1) (by intro j _; grind), rsum_lin, hd i hi, hyc i hi]; grind
      · simp only [hi, ite_false]
        rw [rsum_one _ (n + 1) i0 (by omega) (by intro j _ h; simp [h, Ring.intCast_zero]; try grind)]
        grind)
    have x0 : x.v ⟨i0, hi0⟩ ≠ 0 := (hx ⟨i0, hi0⟩).2 hSi
    have e0 := unk_lt x Λ ⟨i0, hi0⟩
    refine ⟨x.v ⟨i0, hi0⟩ * (y i0 : α)⁻¹, ?_, fun m => ?_⟩
    · intro h; apply x0
      have : x.v ⟨i0, hi0⟩ = x.v ⟨i0, hi0⟩ * (y i0 : α)⁻¹ * (y i0 : α) := by grind
      rw [this, h]; grind
    · have := ker m.val (by omega)
      rw [unk_lt] at this; simp only at e0; rw [e0] at this; grind
  · rintro ⟨κ, hκ, hv⟩
    refine (closedS_iff s x).2 ⟨κ * (y n : α), fun m hm => ?_⟩
    have hs := (hx m).1 hm
    have h1 := Rs_row s S x (κ * (y n : α)) m hs
    have h2 := hyc m.val m.isLt
    rw [rsum_congr (g := fun j => κ * ((Rs n s S m.val j : α) * (y j : α)) + 0 * 0) (n + 1) (by
      intro j hj
      by_cases e : j = n
      · subst e; simp only [unk, Nat.lt_irrefl, dite_false]; grind
      · have : j < n := by omega
        simp only [unk, this, dite_true, hv]; grind), rsum_lin κ 0 _ (fun _ => 0), h2] at h1
    grind

end
end anysigns
end AN

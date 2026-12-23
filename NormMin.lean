-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# Theorem C: the smallest square on the unit sphere, √n · min |x²| → 7/8 (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-22 by insights, an AI agent.
Goes after SquareSym.lean and RingSym.lean. Alejandro Jesús Bermejo Valdés suggested the 1/√n order of decay (letter of
18 December 2026); the constant 7/8 and the proof are ours (the point form, 18 December 2026).

  * `smallest_ge`  lower half with a rate: on |x| = 1, n·|x²|² ≥ (7/8 − 2δ)² whenever 0 < δ ≤ 1/8 and nδ² ≥ 1. Any ordered field.
                   Over ℝ, δ = 1/√n: √n·|x²| ≥ 7/8 − 2/√n for every n ≥ 64
  * `smallest_le`  upper half with a rate: some x with |x| = 1 has n·|x²|² ≤ 49/64 + 30·7/(16a), a = ⌊n/2⌋ − 1. Needs square roots
  * `theoremC`     both together as a limit: for every ε > 0 there is an n₀ such that for all n ≥ n₀ the smallest n·|x²|² on the
                   sphere lies within ε of 49/64 = (7/8)²

Core Lean has no ℝ, so the field is any ordered field; the two hypotheses of `theoremC` (every b ≥ 0 has a square root; every b is
below some natural number `nt k`) are true of ℝ. The minimum itself is not named: the statement bounds every x and exhibits one.
What the formal version adds to our proof by hand: the rates, and no appeal to compactness (no minimiser is needed).
-/

namespace AN
section smallest
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
open Lean.Grind

theorem msq (a : α) : 0 ≤ a * a := by
  have := OrderedRing.sq_nonneg (a := a); grind

/-- The natural number k in the field. -/
def nt : Nat → α
  | 0 => 0
  | k + 1 => nt k + 1

/-- Σ_{i < k} f i. -/
def ns (f : Nat → α) : Nat → α
  | 0 => 0
  | k + 1 => ns f k + f k

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem fsum_ns {n : Nat} (f : Nat → α) : fsum (fun i : Fin n => f i.val) = ns f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, ns, Fin.val_castSucc, Fin.val_last, ih]

theorem ns_nonneg (f : Nat → α) (h : ∀ i, 0 ≤ f i) (k : Nat) : 0 ≤ ns f k := by
  induction k with
  | zero => simp only [ns]; grind
  | succ k ih => simp only [ns]; have := h k; grind

/-- c² and (Δw)² along a string of points z, with w = z². -/
def cc (z : Nat → α) (m : Nat) : α := (z (m + 1) - z m) * (z (m + 1) - z m)
def dw (z : Nat → α) (m : Nat) : α :=
  (z (m + 1) * z (m + 1) - z m * z m) * (z (m + 1) * z (m + 1) - z m * z m)

/-- Cauchy–Schwarz with a free slope g, walking down to k and then up to k + l. -/
theorem slope_down (w : Nat → α) (g : α) (k : Nat) :
    2 * g * (w 0 - w k) ≤ nt k * (g * g) + ns (fun m => (w (m + 1) - w m) * (w (m + 1) - w m)) k := by
  induction k with
  | zero => simp only [nt, ns]; grind
  | succ k ih => simp only [nt, ns]; have := msq (g + (w (k + 1) - w k)); grind
theorem slope_up (w : Nat → α) (g : α) (k l : Nat) :
    2 * g * (w (k + l) - w k) + nt k * (g * g) + ns (fun m => (w (m + 1) - w m) * (w (m + 1) - w m)) k
      ≤ nt (k + l) * (g * g) + ns (fun m => (w (m + 1) - w m) * (w (m + 1) - w m)) (k + l) := by
  induction l with
  | zero => simp only [Nat.add_zero]; grind
  | succ l ih => simp only [← Nat.add_assoc, nt, ns]; have := msq (g - (w (k + l + 1) - w (k + l))); grind

/-- (w_0 − w_k + w_n − w_k)² ≤ n · Σ (Δw)². -/
theorem dip_bound (w : Nat → α) (n k : Nat) (hk : k ≤ n) (hn : 0 < nt (α := α) n) :
    (w 0 + w n - 2 * w k) * (w 0 + w n - 2 * w k)
      ≤ nt n * ns (fun m => (w (m + 1) - w m) * (w (m + 1) - w m)) n := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have key : ∀ g, 2 * g * (w 0 + w (k + l) - 2 * w k) ≤ nt (k + l) * (g * g)
      + ns (fun m => (w (m + 1) - w m) * (w (m + 1) - w m)) (k + l) := by
    intro g; have a := slope_down w g k; have b := slope_up w g k l; grind
  generalize w 0 + w (k + l) - 2 * w k = T at key ⊢
  generalize ns (fun m => (w (m + 1) - w m) * (w (m + 1) - w m)) (k + l) = Q at key ⊢
  generalize nt (α := α) (k + l) = M at key hn ⊢
  have h := key (T * M⁻¹)
  have hM : M * M⁻¹ = 1 := by grind
  have e1 : M * (T * M⁻¹ * (T * M⁻¹)) = T * T * M⁻¹ := by grind
  have e2 : 2 * (T * M⁻¹) * T = 2 * (T * T * M⁻¹) := by grind
  rw [e1, e2] at h
  have h' : T * T * M⁻¹ ≤ Q := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left h' (c := M) (by grind)
  have e3 : M * (T * T * M⁻¹) = T * T := by grind
  rwa [e3] at this

theorem pos_of_mul_pos {a b : α} (hb : 0 < b) (h : 0 < a * b) : 0 < a := by
  apply Classical.byContradiction; intro hn
  have := OrderedRing.mul_nonneg (a := -a) (b := b) (by grind) (by grind)
  grind
theorem lt_of_sq {a b : α} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  apply Classical.byContradiction; intro hn
  have h1 : b ≤ a := by grind
  have := OrderedRing.mul_nonneg (a := a - b) (b := a + b) (by grind) (by grind)
  grind
theorem sq_mono {a b : α} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have := OrderedRing.mul_nonneg (a := b - a) (b := a + b) (by grind) (by grind)
  grind

/-- If both squares exceed μ, so does |z z'|. -/
theorem prod_big {z y μ : α} (hμ : 0 ≤ μ) (hz : μ < z * z) (hy : μ < y * y) : μ < z * y ∨ μ < -(z * y) := by
  have h : μ * μ < (z * y) * (z * y) := by
    have h1 := OrderedRing.mul_pos (a := z * z - μ) (b := y * y) (by grind) (by grind)
    have h2 := OrderedRing.mul_nonneg (a := μ) (b := y * y - μ) hμ (by grind)
    grind
  by_cases hs : 0 ≤ z * y
  · left; exact lt_of_sq hs h
  · right; exact lt_of_sq (by grind) (by grind)

/-- A step that keeps the sign is cheap in c²; a step that changes it carries at least 4μ. -/
theorem step_keep {z y μ : α} (hμ : 1 / 16 ≤ μ) (hz : μ < z * z) (hy : μ < y * y) (h : μ < z * y) :
    (y - z) * (y - z) ≤ 4 * ((y * y - z * z) * (y * y - z * z)) := by
  have h1 := OrderedRing.mul_nonneg (a := (y - z) * (y - z)) (b := (y + z) * (y + z) - 1 / 4) (msq _) (by grind)
  grind
theorem step_flip {z y μ : α} (hμ : 0 ≤ μ) (hz : μ < z * z) (hy : μ < y * y) (h : μ < -(z * y)) :
    4 * μ ≤ (y - z) * (y - z) ∧ z * z ≤ (y - z) * (y - z) := by
  constructor
  · grind
  · have := msq y; have := msq z; grind

/-- Count the sign changes: none (then Σc² is cheap), one, or at least two. -/
theorem flips (z : Nat → α) (μ : α) (hμ : 1 / 16 ≤ μ) (n : Nat) (hw : ∀ k, k ≤ n → μ < z k * z k) :
    (0 < z 0 * z n ∧ ns (cc z) n ≤ 4 * ns (dw z) n) ∨
    (z 0 * z n < 0 ∧ 4 * μ ≤ ns (cc z) n ∧ ∃ k, k ≤ n ∧ z k * z k ≤ ns (cc z) n) ∨
    8 * μ ≤ ns (cc z) n := by
  induction n with
  | zero => left; have := hw 0 (Nat.le_refl 0); simp only [ns]; grind
  | succ n ih =>
    have ih := ih (fun k hk => hw k (by omega))
    have hz := hw n (by omega)
    have hy := hw (n + 1) (by omega)
    have wpos : 0 < z n * z n := by grind
    have cpos : 0 ≤ cc z n := msq _
    have dpos : 0 ≤ dw z n := msq _
    have Ppos := ns_nonneg (cc z) (fun i => msq _) n
    have Qpos := ns_nonneg (dw z) (fun i => msq _) n
    simp only [ns]
    rcases prod_big (by grind) hz hy with h | h
    · have s : cc z n ≤ 4 * dw z n := step_keep hμ hz hy h
      rcases ih with ⟨a, b⟩ | ⟨a, b, k, hk, c⟩ | a
      · left; refine ⟨?_, by grind⟩
        have := OrderedRing.mul_pos (a := z 0 * z n) (b := z n * z (n + 1)) a (by grind)
        exact pos_of_mul_pos wpos (by grind)
      · right; left; refine ⟨?_, by grind, k, by omega, by grind⟩
        have := OrderedRing.mul_pos (a := -(z 0 * z n)) (b := z n * z (n + 1)) (by grind) (by grind)
        have := pos_of_mul_pos (a := -(z 0 * z (n + 1))) wpos (by grind)
        grind
      · right; right; grind
    · obtain ⟨s, s'⟩ := step_flip (by grind) hz hy h
      have s : 4 * μ ≤ cc z n := s
      have s' : z n * z n ≤ cc z n := s'
      rcases ih with ⟨a, b⟩ | ⟨a, b, k, hk, c⟩ | a
      · right; left; refine ⟨?_, by grind, n, by omega, by grind⟩
        have := OrderedRing.mul_pos (a := z 0 * z n) (b := -(z n * z (n + 1))) a (by grind)
        have := pos_of_mul_pos (a := -(z 0 * z (n + 1))) wpos (by grind)
        grind
      · right; right; grind
      · right; right; grind

/-- The lower bound on a string of points. r is the real part, P = Σc², Q = Σ(Δw)². -/
theorem lower_points (z : Nat → α) (n : Nat) (r δ : α) (hr : z 0 + z n = 2 * r) (h0 : 0 < δ) (h1 : δ ≤ 1 / 8)
    (hn : 1 ≤ nt n * (δ * δ)) (hN : r * r + ns (cc z) n = 1) :
    (7 / 8 - 2 * δ) * (7 / 8 - 2 * δ)
      ≤ nt n * ((r * r - ns (cc z) n) * (r * r - ns (cc z) n) + ns (dw z) n) := by
  have Ppos := ns_nonneg (cc z) (fun i => msq _) n
  have Qpos := ns_nonneg (dw z) (fun i => msq _) n
  have dd := OrderedRing.mul_pos h0 h0
  have npos : 0 < nt (α := α) n := pos_of_mul_pos dd (by grind)
  have dip := fun k hk => dip_bound (fun m => z m * z m) n k hk npos
  have eQ : ns (fun m => (z (m + 1) * z (m + 1) - z m * z m) * (z (m + 1) * z (m + 1) - z m * z m)) n = ns (dw z) n := rfl
  simp only [eQ] at dip
  have fl := fun μ hμ hw => flips z μ hμ n hw
  generalize ns (cc z) n = P at *
  generalize ns (dw z) n = Q at *
  generalize hD : r * r - P = D at *
  have D2 := msq D
  have goal0 : (0 : α) ≤ 7 / 8 - 2 * δ := by grind
  have small := sq_mono goal0 (b := 1) (by grind)
  apply Classical.byContradiction; intro hbad
  have hlt : nt n * (D * D + Q) < 1 := by grind
  have hDQ : D * D + Q < δ * δ := by
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left (a := δ * δ) (b := D * D + Q) (c := nt n) (by grind) (by grind)
    grind
  have Dlt : D < δ := lt_of_sq (by grind) (by grind)
  have Dgt : -D < δ := lt_of_sq (by grind) (by grind)
  have hT : ∀ k, k ≤ n → z 0 * z 0 + z n * z n - 2 * (z k * z k) < 7 / 8 - 2 * δ := by
    intro k hk; apply Classical.byContradiction; intro h
    have a := sq_mono goal0 (b := z 0 * z 0 + z n * z n - 2 * (z k * z k)) (by grind)
    have b := dip k hk
    have c := OrderedRing.mul_nonneg (a := nt n) (b := D * D) (by grind) D2
    grind
  have ends : 2 * (r * r) ≤ z 0 * z 0 + z n * z n := by
    have := msq (z 0 - z n)
    have e : (z 0 + z n) * (z 0 + z n) = 4 * (r * r) := by rw [hr]; grind
    grind
  have d8 : δ * δ ≤ 1 / 8 * δ := by
    have := OrderedRing.mul_le_mul_of_nonneg_left h1 (c := δ) (by grind); grind
  rcases fl (1 / 16 + δ / 2) (by grind) (by intro k hk; have := hT k hk; grind) with ⟨-, a⟩ | ⟨a, -, k, hk, b⟩ | a
  · grind
  · have := hT k hk
    have e : (z 0 + z n) * (z 0 + z n) = 4 * (r * r) := by rw [hr]; grind
    grind
  · grind

end smallest
end AN
namespace AN
section smallest2
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
open Lean.Grind

/-- |x|², the Euclidean norm squared in the basis 1, e_1, …, e_n. -/
def N2 {n : Nat} (x : A α n) : α := x.r * x.r + fsum (fun a => x.v a * x.v a)

/-- The points of x as a sequence on ℕ. -/
def pts {n : Nat} (x : A α n) (k : Nat) : α := if h : k < n + 1 then pt x ⟨k, h⟩ else 0

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
/-- |x|² = r² + Σc² and |x²|² = (r² − Σc²)² + Σ(Δw)², read on the points. -/
theorem N2_pts {n : Nat} (h2 : (2 : α) ≠ 0) (x : A α n) :
    N2 x = x.r * x.r + ns (cc (pts x)) n ∧
    N2 (mul x x) = (x.r * x.r - ns (cc (pts x)) n) * (x.r * x.r - ns (cc (pts x)) n) + ns (dw (pts x)) n := by
  have p0 : ∀ i : Fin n, pts x i.val = pt x i.castSucc := by
    intro i; have := i.isLt
    have h : i.val < n + 1 := by omega
    simp only [pts, h, dite_true]; rfl
  have p1 : ∀ i : Fin n, pts x (i.val + 1) = pt x i.succ := by
    intro i; have := i.isLt
    have h : i.val + 1 < n + 1 := by omega
    simp only [pts, h, dite_true]; rfl
  have a : fsum (fun a => x.v a * x.v a) = ns (cc (pts x)) n := by
    rw [← fsum_ns]; congr 1; funext i; unfold cc; rw [p0, p1, pt_step h2]
  have b : fsum (fun a => (mul x x).v a * (mul x x).v a) = ns (dw (pts x)) n := by
    rw [← fsum_ns]; congr 1; funext i; unfold dw; rw [p0, p1, ← pt_step h2, pt_sq h2, pt_sq h2]; grind
  refine ⟨by unfold N2; rw [a], ?_⟩
  unfold N2; rw [b]; simp only [mul, a]

theorem two_ne' : (2 : α) ≠ 0 := by grind

/-- **Theorem C, lower half, with its rate.** On |x| = 1, n·|x²|² ≥ (7/8 − 2δ)² whenever 0 < δ ≤ 1/8 and n·δ² ≥ 1.
Over ℝ take δ = 1/√n: √n·|x²| ≥ 7/8 − 2/√n for n ≥ 64. Any ordered field; no square roots, no limits. -/
theorem smallest_ge {n : Nat} (δ : α) (h0 : 0 < δ) (h1 : δ ≤ 1 / 8) (hn : 1 ≤ nt n * (δ * δ)) (x : A α n) (hx : N2 x = 1) :
    (7 / 8 - 2 * δ) * (7 / 8 - 2 * δ) ≤ nt n * N2 (mul x x) := by
  have h2 := two_ne' (α := α)
  obtain ⟨a, b⟩ := N2_pts h2 x
  rw [b]; rw [a] at hx
  refine lower_points (pts x) n x.r δ ?_ h0 h1 hn hx
  have e := pt_ends h2 x
  have q0 : pts x 0 = pt x 0 := by simp only [pts, Nat.zero_lt_succ, dite_true]; rfl
  have q1 : pts x n = pt x (Fin.last n) := by simp only [pts, Nat.lt_succ_self, dite_true]; rfl
  rw [q0, q1]; exact e

/-! ### The upper half: a point that comes within O(1/n) -/

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem ns_add (f : Nat → α) (k l : Nat) : ns f (k + l) = ns f k + ns (fun i => f (k + i)) l := by
  induction l with
  | zero => simp only [Nat.add_zero, ns]; grind
  | succ l ih => simp only [ns, ih]; grind
omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem ns_const (f : Nat → α) (c : α) (k : Nat) (h : ∀ i, i < k → f i = c) : ns f k = nt k * c := by
  induction k with
  | zero => simp only [ns, nt]; grind
  | succ k ih => simp only [ns, nt]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]; grind
theorem ns_le (f : Nat → α) (c : α) (k : Nat) (h : ∀ i, i < k → f i ≤ c) : ns f k ≤ nt k * c := by
  induction k with
  | zero => simp only [ns, nt]; grind
  | succ k ih => simp only [ns, nt]; have := ih (fun i hi => h i (by omega)); have := h k (by omega); grind
theorem nt_mono {i j : Nat} (h : i ≤ j) : nt (α := α) i ≤ nt j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]; grind
  | succ j ih =>
    by_cases e : i = j + 1
    · rw [e]; grind
    · have := ih (by omega); have := OrderedRing.zero_lt_one (R := α); simp only [nt]; grind

theorem quarter_le {g : α} (h : 0 ≤ g) (hg : 1 / 16 ≤ g * g) : 1 / 4 ≤ g := by
  apply Classical.byContradiction; intro hn
  have := OrderedRing.mul_nonneg (a := 1 / 4 - g) (b := g) (by grind) h
  grind
theorem small_step {z y s : α} (hz : 1 / 4 ≤ z) (hy : 1 / 4 ≤ y) (h : (y * y - z * z) * (y * y - z * z) = s * s) :
    (y - z) * (y - z) ≤ 4 * (s * s) := by
  have h0 := sq_mono (a := 1 / 2) (b := y + z) (by grind) (by grind)
  have h1 := OrderedRing.mul_nonneg (a := (y - z) * (y - z)) (b := (y + z) * (y + z) - 1 / 4) (msq _) (by grind)
  grind

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem N2_smul {n : Nat} (c : α) (x : A α n) : N2 (smul c x) = c * c * N2 x := by
  have : (fun a => (smul c x).v a * (smul c x).v a) = fun a => c * c * (x.v a * x.v a) := by
    funext a; simp only [smul]; grind
  unfold N2; rw [this, fsum_mul]; simp only [smul]; grind
theorem N2_nonneg {n : Nat} (x : A α n) : 0 ≤ N2 x := by
  have h2 := two_ne' (α := α)
  rw [(N2_pts h2 x).1]
  have := ns_nonneg (cc (pts x)) (fun i => msq _) n; have := msq x.r; grind

/-- Fall from g 0 to g a, jump to −g a, jump back, climb back to g 0. -/
def dip (g : Nat → α) (a i : Nat) : α := if i ≤ a then g i else if i = a + 1 then - g a else g (2 * a + 2 - i)

theorem dip_sums (g : Nat → α) (a : Nat) (s : α) (g0 : ∀ i, i ≤ a → 0 ≤ g i)
    (gg : ∀ i, i ≤ a → g i * g i = 1 / 2 - nt i * s) (hs : nt a * s = 7 / 16) (sp : 0 < s) :
    1 / 2 ≤ ns (cc (dip g a)) (2 * a + 2) ∧ ns (cc (dip g a)) (2 * a + 2) ≤ 1 / 2 + 7 / 2 * s ∧
    ns (dw (dip g a)) (2 * a + 2) = 7 / 8 * s := by
  have w : ∀ i, i ≤ a → 1 / 4 ≤ g i := by
    intro i hi; apply quarter_le (g0 i hi); rw [gg i hi]
    have := OrderedRing.mul_nonneg (a := nt a - nt i) (b := s) (by have := nt_mono (α := α) hi; grind) (by grind)
    grind
  have st : ∀ i, i < a → (g (i + 1) * g (i + 1) - g i * g i) * (g (i + 1) * g (i + 1) - g i * g i) = s * s := by
    intro i hi; rw [gg i (by omega), gg (i + 1) (by omega)]; simp only [nt]; grind
  have L0 : ∀ i, i ≤ a → dip g a i = g i := by intro i hi; simp only [dip, hi, ite_true]
  have M0 : dip g a (a + 1) = - g a := by
    have h1 : ¬ a + 1 ≤ a := by omega
    simp only [dip, h1, ite_true, ite_false]
  have R0 : ∀ i, i ≤ a → dip g a (a + 2 + i) = g (a - i) := by
    intro i hi
    have h1 : ¬ a + 2 + i ≤ a := by omega
    have h2 : ¬ a + 2 + i = a + 1 := by omega
    have h3 : 2 * a + 2 - (a + 2 + i) = a - i := by omega
    simp only [dip, h1, h2, h3, ite_false]
  have split : ∀ f : Nat → α, ns f (2 * a + 2) = ns f a + f a + f (a + 1) + ns (fun i => f (a + 2 + i)) a := by
    intro f; have : 2 * a + 2 = a + 2 + a := by omega
    rw [this, ns_add]; simp only [ns]
  have ga : g a * g a = 1 / 16 := by rw [gg a (Nat.le_refl a), hs]; grind
  have c1 : cc (dip g a) a = 1 / 4 := by unfold cc; rw [M0, L0 a (Nat.le_refl a)]; grind
  have c2 : cc (dip g a) (a + 1) = 1 / 4 := by
    have := R0 0 (by omega); simp only [Nat.add_zero, Nat.sub_zero] at this
    unfold cc; rw [M0, this]; grind
  have d1 : dw (dip g a) a = 0 := by unfold dw; rw [M0, L0 a (Nat.le_refl a)]; grind
  have d2 : dw (dip g a) (a + 1) = 0 := by
    have := R0 0 (by omega); simp only [Nat.add_zero, Nat.sub_zero] at this
    unfold dw; rw [M0, this]; grind
  have dL : ∀ i, i < a → dw (dip g a) i = s * s := by
    intro i hi; unfold dw; rw [L0 i (by omega), L0 (i + 1) (by omega)]; exact st i hi
  have cL : ∀ i, i < a → cc (dip g a) i ≤ 4 * (s * s) := by
    intro i hi; unfold cc; rw [L0 i (by omega), L0 (i + 1) (by omega)]
    exact small_step (w i (by omega)) (w (i + 1) (by omega)) (st i hi)
  have R1 : ∀ i, i < a → ∃ j, j < a ∧ dip g a (a + 2 + i) = g (j + 1) ∧ dip g a (a + 2 + i + 1) = g j := by
    intro i hi; refine ⟨a - (i + 1), by omega, ?_, ?_⟩
    · rw [R0 i (by omega)]; congr 1; omega
    · exact R0 (i + 1) (by omega)
  have dR : ∀ i, i < a → dw (dip g a) (a + 2 + i) = s * s := by
    intro i hi; obtain ⟨j, hj, e1, e2⟩ := R1 i hi
    unfold dw; rw [e1, e2, ← st j hj]; grind
  have cR : ∀ i, i < a → cc (dip g a) (a + 2 + i) ≤ 4 * (s * s) := by
    intro i hi; obtain ⟨j, hj, e1, e2⟩ := R1 i hi
    have := small_step (w j (by omega)) (w (j + 1) (by omega)) (st j hj)
    unfold cc; rw [e1, e2]; grind
  have e : nt a * (s * s) = 7 / 16 * s := by grind
  have a1 := ns_le _ _ a cL
  have a2 := ns_le _ _ a cR
  have b1 := ns_nonneg (cc (dip g a)) (fun i => msq _) a
  have b2 := ns_nonneg (fun i => cc (dip g a) (a + 2 + i)) (fun i => msq _) a
  refine ⟨?_, ?_, ?_⟩
  · rw [split, c1, c2]; grind
  · rw [split, c1, c2]; grind
  · rw [split, d1, d2, ns_const _ _ a dL, ns_const _ _ a dR]; grind

/-- **Theorem C, upper half, with its rate**, for n = 2a + 2 and n = 2a + 3, where s = 7/(16a): there is an x with |x| = 1
and n·|x²|² ≤ 49/64 + 30 s. Needs square roots of non-negative numbers (true in ℝ). -/
theorem smallest_le (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (a : Nat) (ha : 1 ≤ a) (s : α)
    (hs : nt a * s = 7 / 16) (n : Nat) (hn : n = 2 * a + 2 ∨ n = 2 * a + 3) :
    ∃ x : A α n, N2 x = 1 ∧ nt n * N2 (mul x x) ≤ 49 / 64 + 30 * s := by
  have h2 := two_ne' (α := α)
  have one0 := OrderedRing.zero_lt_one (R := α)
  have a1 : (1 : α) ≤ nt a := by have := nt_mono (α := α) ha; simp only [nt] at this; grind
  have sp : 0 < s := pos_of_mul_pos (b := nt a) (by grind) (by grind)
  have sl : s ≤ 7 / 16 := by
    have := OrderedRing.mul_nonneg (a := nt a - 1) (b := s) (by grind) (by grind); grind
  have hroot : ∀ i, ∃ c, 0 ≤ c ∧ (i ≤ a → c * c = 1 / 2 - nt i * s) := by
    intro i
    by_cases hi : i ≤ a
    · have := OrderedRing.mul_nonneg (a := nt a - nt i) (b := s) (by have := nt_mono (α := α) hi; grind) (by grind)
      obtain ⟨c, c0, cc⟩ := hsqrt (1 / 2 - nt i * s) (by grind)
      exact ⟨c, c0, fun _ => cc⟩
    · exact ⟨0, by grind, fun h => absurd h hi⟩
  let g : Nat → α := fun i => Classical.choose (hroot i)
  have g0 : ∀ i, 0 ≤ g i := fun i => (Classical.choose_spec (hroot i)).1
  have gg : ∀ i, i ≤ a → g i * g i = 1 / 2 - nt i * s := fun i => (Classical.choose_spec (hroot i)).2
  obtain ⟨P1, P2, Q⟩ := dip_sums g a s (fun i _ => g0 i) gg hs sp
  -- the point at rank 2a + 2
  let x : A α (2 * a + 2) := unpt (fun m => dip g a m.val)
  have hp : ∀ k, k ≤ 2 * a + 2 → pts x k = dip g a k := by
    intro k hk
    have h : k < 2 * a + 2 + 1 := by omega
    simp only [pts, h, dite_true]; show pt (unpt _) _ = _; rw [pt_unpt h2]
  have ex : ∀ (f : Nat → α) (f' : Nat → α) k, (∀ i, i < k → f i = f' i) → ns f k = ns f' k := by
    intro f f' k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro h; simp only [ns]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]
  have eP : ns (cc (pts x)) (2 * a + 2) = ns (cc (dip g a)) (2 * a + 2) := by
    apply ex; intro i hi; unfold cc; rw [hp i (by omega), hp (i + 1) (by omega)]
  have eQ : ns (dw (pts x)) (2 * a + 2) = ns (dw (dip g a)) (2 * a + 2) := by
    apply ex; intro i hi; unfold dw; rw [hp i (by omega), hp (i + 1) (by omega)]
  have xr : x.r * x.r = 1 / 2 := by
    have e := pt_ends h2 x
    have q0 : pt x 0 = g 0 := by
      show pt (unpt _) _ = _; rw [pt_unpt h2]; simp [dip]
    have q1 : pt x (Fin.last (2 * a + 2)) = g 0 := by
      show pt (unpt _) _ = _; rw [pt_unpt h2]
      have h1 : ¬ 2 * a + 2 ≤ a := by omega
      have h2 : ¬ 2 * a + 2 = a + 1 := by omega
      simp only [dip, Fin.val_last, h1, h2, ite_false, Nat.sub_self]
    have g00 := gg 0 (by omega)
    rw [q0, q1] at e; simp only [nt] at g00
    have : x.r = g 0 := by grind
    rw [this, g00]; grind
  obtain ⟨n1, n2⟩ := N2_pts h2 x
  rw [eP, xr] at n1; rw [eP, eQ, xr, Q] at n2
  generalize ns (cc (dip g a)) (2 * a + 2) = P at *
  have eb : (1 / 2 - P) * (1 / 2 - P) ≤ 49 / 4 * (s * s) := by
    have := sq_mono (a := P - 1 / 2) (b := 7 / 2 * s) (by grind) (by grind); grind
  -- any rank that holds a copy of x with the same two norms will do
  have fin : ∀ y : A α n, N2 y = N2 x → N2 (mul y y) = N2 (mul x x) →
      ∃ y : A α n, N2 y = 1 ∧ nt n * N2 (mul y y) ≤ 49 / 64 + 30 * s := by
    intro y e1 e2
    have big : 1 ≤ N2 y := by rw [e1, n1]; grind
    have hi : N2 y * (N2 y)⁻¹ = 1 := by grind
    have ip : 0 < (N2 y)⁻¹ := pos_of_mul_pos (b := N2 y) (by grind) (by grind)
    have il : (N2 y)⁻¹ ≤ 1 := by
      have := OrderedRing.mul_nonneg (a := N2 y - 1) (b := (N2 y)⁻¹) (by grind) (by grind); grind
    obtain ⟨c, c0, c2⟩ := hsqrt (N2 y)⁻¹ (by grind)
    refine ⟨smul c y, by rw [N2_smul, c2]; grind, ?_⟩
    have e : mul (smul c y) (smul c y) = smul (c * c) (mul y y) := by
      rw [mul_smul_left, mul_smul_right]; apply A.ext' <;> simp only [smul] <;> grind
    rw [e, N2_smul, c2, e2, n2]
    have np : (0 : α) ≤ nt n := by have := nt_mono (α := α) (Nat.zero_le n); simp only [nt] at this ⊢; grind
    have ntb : nt (α := α) n ≤ 2 * nt a + 3 := by
      have d : ∀ k, nt (α := α) (2 * k) = 2 * nt k := by
        intro k; induction k with
        | zero => simp only [nt]; grind
        | succ k ih => show nt (2 * k + 1 + 1) = _; simp only [nt, ih]; grind
      rcases hn with rfl | rfl
      · show nt (2 * a + 1 + 1) ≤ _; simp only [nt, d]; grind
      · show nt (2 * a + 1 + 1 + 1) ≤ _; simp only [nt, d]; grind
    have ss := OrderedRing.mul_pos sp sp
    have ssl : s * s ≤ 7 / 16 * s := by have := OrderedRing.mul_le_mul_of_nonneg_left sl (c := s) (by grind); grind
    have B0 : 0 ≤ (1 / 2 - P) * (1 / 2 - P) + 7 / 8 * s := by have := msq (1 / 2 - P); grind
    generalize hB : (1 / 2 - P) * (1 / 2 - P) + 7 / 8 * s = B at *
    have Bl : B ≤ 49 / 4 * (s * s) + 7 / 8 * s := by grind
    have il2 : (N2 y)⁻¹ * (N2 y)⁻¹ ≤ 1 := by have := sq_mono (a := (N2 y)⁻¹) (b := 1) (by grind) il; grind
    have k1 : (N2 y)⁻¹ * (N2 y)⁻¹ * B ≤ B := by
      have := OrderedRing.mul_nonneg (a := 1 - (N2 y)⁻¹ * (N2 y)⁻¹) (b := B) (by grind) B0; grind
    have k2 := OrderedRing.mul_le_mul_of_nonneg_left k1 np
    have k3 := OrderedRing.mul_nonneg (a := 2 * nt a + 3 - nt n) (b := B) (by grind) B0
    have k4 := OrderedRing.mul_nonneg (a := 2 * nt a + 3) (b := 49 / 4 * (s * s) + 7 / 8 * s - B) (by grind) (by grind)
    have k5 : nt a * (s * s) = 7 / 16 * s := by grind
    grind
  rcases hn with rfl | rfl
  · exact fin x rfl rfl
  · -- an odd rank: leave one slot empty (`skip_mul`)
    have hN : ∀ y : A α (2 * a + 2), N2 (skip (Fin.last (2 * a + 2)) y) = N2 y := by
      intro y
      have : (fun q => ins (Fin.last (2 * a + 2)) y.v q * ins (Fin.last (2 * a + 2)) y.v q)
          = ins (Fin.last (2 * a + 2)) (fun q => y.v q * y.v q) := by
        funext q; unfold ins; split
        · rfl
        · split
          · grind
          · rfl
      simp only [N2, skip, this, fsum_ins]
    refine fin (skip (Fin.last (2 * a + 2)) x) (hN x) ?_
    have := skip_mul (1 : α) (Fin.last (2 * a + 2)) x x
    rw [mulT_one, mulT_one] at this
    rw [← this, hN]

/-- **Theorem C.** √n · min_{|x| = 1} |x²| → 7/8, in the form: for every ε > 0 there is an n₀ such that for all n ≥ n₀,
n·|x²|² ≥ 49/64 − ε for every x with |x| = 1, and n·|x²|² ≤ 49/64 + ε for some such x. The two hypotheses on the field (square
roots, no infinite elements) hold in ℝ. The 1/√n order of decay was suggested by Bermejo Valdés. -/
theorem theoremC (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (harch : ∀ b : α, ∃ k, b ≤ nt k) (ε : α) (hε : 0 < ε) :
    ∃ n₀, ∀ n, n₀ ≤ n → (∀ x : A α n, N2 x = 1 → 49 / 64 - ε ≤ nt n * N2 (mul x x)) ∧
      ∃ x : A α n, N2 x = 1 ∧ nt n * N2 (mul x x) ≤ 49 / 64 + ε := by
  have inv_pos : ∀ b : α, 0 < b → 0 < b⁻¹ ∧ b * b⁻¹ = 1 := by
    intro b hb; have : b * b⁻¹ = 1 := by grind
    exact ⟨pos_of_mul_pos (b := b) hb (by have := OrderedRing.zero_lt_one (R := α); grind), this⟩
  obtain ⟨i1, i2⟩ := inv_pos (8 * ε + 4) (by grind)
  have dpos := OrderedRing.mul_pos hε i1
  generalize hδ : ε * (8 * ε + 4)⁻¹ = δ at dpos
  have dd : δ * (8 * ε + 4) = ε := by grind
  have de := OrderedRing.mul_pos dpos hε
  have d8 : δ ≤ 1 / 8 := by
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_pos (a := δ - 1 / 8) (b := ε) (by grind) hε
    grind
  have d4 : 4 * δ ≤ ε := by grind
  obtain ⟨j1, j2⟩ := inv_pos δ dpos
  obtain ⟨k1, k2⟩ := inv_pos ε hε
  obtain ⟨m, hm⟩ := harch (δ⁻¹ * δ⁻¹)
  obtain ⟨a₀, ha₀⟩ := harch (14 * ε⁻¹)
  refine ⟨m + 2 * a₀ + 5, fun n hn => ⟨fun x hx => ?_, ?_⟩⟩
  · have hmn : nt (α := α) m ≤ nt n := nt_mono (by omega)
    have h1 : 1 ≤ nt n * (δ * δ) := by
      have := OrderedRing.mul_nonneg (a := nt n - δ⁻¹ * δ⁻¹) (b := δ * δ) (by grind) (msq _)
      have e : δ⁻¹ * δ⁻¹ * (δ * δ) = 1 := by grind
      grind
    have h := smallest_ge δ dpos d8 h1 x hx
    have := msq δ
    grind
  · let a := (n - 2) / 2
    have a1 : 1 ≤ a := by show 1 ≤ (n - 2) / 2; omega
    have a2 : a₀ ≤ a := by show a₀ ≤ (n - 2) / 2; omega
    have hna : n = 2 * a + 2 ∨ n = 2 * a + 3 := by
      show n = 2 * ((n - 2) / 2) + 2 ∨ n = 2 * ((n - 2) / 2) + 3; omega
    have nb : 14 * ε⁻¹ ≤ nt (α := α) a := by have := nt_mono (α := α) a2; grind
    have np : 0 < nt (α := α) a := by grind
    obtain ⟨p1, p2⟩ := inv_pos (nt a) np
    obtain ⟨x, hx, h⟩ := smallest_le hsqrt a a1 (7 / 16 * (nt a)⁻¹) (by grind) n hna
    refine ⟨x, hx, ?_⟩
    have q := OrderedRing.mul_nonneg (a := nt a - 14 * ε⁻¹) (b := ε * (nt a)⁻¹) (by grind) (by have := OrderedRing.mul_pos hε p1; grind)
    have e1 : nt a * (ε * (nt a)⁻¹) = ε := by grind
    have e2 : 14 * ε⁻¹ * (ε * (nt a)⁻¹) = 14 * (nt a)⁻¹ := by grind
    grind

end smallest2
end AN

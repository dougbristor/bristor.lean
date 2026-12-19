-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The 2ⁿ − 1 complex planes of the ranked multiplication, at every rank (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-19. The statement and its proof by hand are in
"The 2ⁿ − 1 complex planes of the ranked multiplication" (Doug Bristor, 18 December 2026). The count itself is prior art:
Boujemaa, Micali and Rachidi, Automorphisms in Lotka–Volterra algebras, Algebras Groups Geom. 18 (2001), Théorème 3.7.

    e_a² = −1,   e_a e_b = sgn(b − a) e_b  (a ≠ b),   1 the identity        (the i-roll: i·j = +j)

An element of Aₙ is `(r, v)`: real part r, and v = [c₁, …, cₙ], the coefficients of e₁ … eₙ, LOWEST rank first.

How the chain closes (same shape as Bristor.lean):
  * `mulV` is defined by adding a new lowest unit e₁ in front of Aₙ₋₁. The step is derived from the rule:
      (r + a e₁ + X)(s + b e₁ + Y) = (r + X)(s + Y) + (rb + as − b·ΣX) e₁ − ab + a·Y,
    because e₁·e_q = +e_q and e_p·e₁ = −e₁ for p > 1. It is not trusted: it is checked.
  * `table_diag`, `table_lt`, `table_gt`, `one_mul`, `mul_one`: on every pair of basis units, at every n,
    `mulV` IS the rule (e_a² = −1, e_a e_b = +e_b for a < b, −e_b for a > b, 1 the identity).
  * `mul_add_left`, `mul_add_right`, `mul_smul_left`, `mul_smul_right`: `mulV` is bilinear (equal lengths).
    With the table, `mulV` is the bilinear extension of the rule, at every rank.
  * `agrees_B3` (bridge_B3.lean): at n = 3 it is `B3.mul` of Bristor.lean. check.sh also runs every case in
    vectors/vectors.json (ranks 2, 3, 4, 5, 7) through `mulV`.

Then the theorem (`plane_iff`, `uS_closed`, `uS_sq`, `sheared_root`, `planes_distinct`, `uS_ne_zero`, `nonempty_count`):
  span{1, x} is closed under the product  ⟺  the vector part of x is κ·u_S for a scalar κ and a subset S,
  u_S = e_{a₁} − e_{a₂} + e_{a₃} − …   (alternating in rank order over S),
  u_S² = −k + λ·u_S with λ = 1 − (k mod 2)  (k = |S|),   and for k even (2u_S − 1)² = −(4k − 1).
Different non-empty S give different planes (`planes_distinct`; `uS_ne_zero`: each is really two-dimensional), and
there are 2ⁿ − 1 non-empty S (`nonempty_count`, over `subsets n`, which is complete and duplicate-free).
Control: `same_sign_not_closed` (i + j is not closed at rank 2, for any b).

Proof route: the paper's steps 2–4. `sq_closed` is step 2 (u² = −Σc² + Σ c_m Q_m e_m, written with the head
sum h carried along the list); `closed_iff_Q` is step 3's "Q constant on the support" (this needs a field:
cancelling a non-zero c_m); `Q_to_K` rewrites Q_m = λ as the prefix-sum test 2·H_m + c_m = K, and `K_alt`
reads the alternation off that test (no field needed).

Not proved here, and said so: the paper's all-signs remark (any signs s_ab give 2ⁿ − 1); that each plane is a
copy of ℂ needs λ² − 4k < 0, an inequality, so we prove the identities that give it (u_S² = −k + λu_S with
λ ∈ {0, 1}; the sheared root's square) and leave the sign to arithmetic; the t-scaling remark. The pieces compose
into "closed planes ↔ non-empty subsets, 2ⁿ − 1 of them"; that sentence is not itself one Lean statement.
Lean checks the statement it is given.
-/

namespace BN

/-! ## Lists as coefficient vectors -/

section ring
variable {α : Type} [Lean.Grind.CommRing α]

def addL : List α → List α → List α
  | a :: xs, b :: ys => (a + b) :: addL xs ys
  | _, _ => []

def smulL (c : α) : List α → List α
  | [] => []
  | a :: xs => (c * a) :: smulL c xs

def sumL : List α → α
  | [] => 0
  | a :: xs => a + sumL xs

def sumsq : List α → α
  | [] => 0
  | a :: xs => a * a + sumsq xs

def zeros : Nat → List α
  | 0 => []
  | n + 1 => 0 :: zeros n

@[simp] theorem addL_cons (a b : α) (xs ys : List α) : addL (a :: xs) (b :: ys) = (a + b) :: addL xs ys := rfl
@[simp] theorem addL_nil_left (ys : List α) : addL [] ys = [] := by cases ys <;> rfl
@[simp] theorem smulL_nil (c : α) : smulL c [] = [] := rfl
@[simp] theorem smulL_cons (c a : α) (xs : List α) : smulL c (a :: xs) = (c * a) :: smulL c xs := rfl
@[simp] theorem sumL_nil : sumL ([] : List α) = 0 := rfl
@[simp] theorem sumL_cons (a : α) (xs : List α) : sumL (a :: xs) = a + sumL xs := rfl
@[simp] theorem sumsq_nil : sumsq ([] : List α) = 0 := rfl
@[simp] theorem sumsq_cons (a : α) (xs : List α) : sumsq (a :: xs) = a * a + sumsq xs := rfl
@[simp] theorem zeros_zero : zeros 0 = ([] : List α) := rfl
@[simp] theorem zeros_succ (n : Nat) : zeros (n + 1) = (0 : α) :: zeros n := rfl

theorem length_smulL (c : α) (xs : List α) : (smulL c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem length_zeros (n : Nat) : (zeros n : List α).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem length_addL (xs ys : List α) (h : xs.length = ys.length) : (addL xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih => cases ys with
    | nil => simp at h
    | cons b ys => simp at h; simp [ih ys h]

theorem sumL_zeros (n : Nat) : sumL (zeros n : List α) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]; grind

theorem smulL_zeros (c : α) (n : Nat) : smulL c (zeros n : List α) = zeros n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]; grind

theorem addL_zeros_left (n : Nat) (ys : List α) (h : ys.length = n) : addL (zeros n) ys = ys := by
  induction n generalizing ys with
  | zero => cases ys <;> simp_all
  | succ n ih => cases ys with
    | nil => simp at h
    | cons b ys => simp at h; simp [ih ys h]; grind

theorem addL_zeros_right (n : Nat) (xs : List α) (h : xs.length = n) : addL xs (zeros n) = xs := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [addL]
  | succ n ih => cases xs with
    | nil => simp at h
    | cons a xs => simp at h; simp [ih xs h]; grind

theorem smulL_zero (xs : List α) : smulL 0 xs = zeros xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; grind

theorem smulL_one (xs : List α) : smulL 1 xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; grind

theorem smulL_smulL (c d : α) (xs : List α) : smulL c (smulL d xs) = smulL (c * d) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; grind

theorem sumL_addL (xs ys : List α) (h : xs.length = ys.length) : sumL (addL xs ys) = sumL xs + sumL ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; grind
  | cons a xs ih => cases ys with
    | nil => simp at h
    | cons b ys => simp at h; simp [ih ys h]; grind

theorem sumL_smulL (c : α) (xs : List α) : sumL (smulL c xs) = c * sumL xs := by
  induction xs with
  | nil => simp; grind
  | cons a xs ih => simp [ih]; grind

theorem addL_comm (xs ys : List α) : addL xs ys = addL ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [addL]
  | cons a xs ih => cases ys with
    | nil => simp [addL]
    | cons b ys => simp [ih ys]; grind

theorem addL_assoc (xs ys zs : List α) : addL (addL xs ys) zs = addL xs (addL ys zs) := by
  induction xs generalizing ys zs with
  | nil => simp
  | cons a xs ih => cases ys with
    | nil => simp [addL]
    | cons b ys => cases zs with
      | nil => simp [addL]
      | cons c zs => simp [ih]; grind

theorem smulL_addL (c : α) (xs ys : List α) : smulL c (addL xs ys) = addL (smulL c xs) (smulL c ys) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih => cases ys with
    | nil => simp [addL]
    | cons b ys => simp [ih]; grind

theorem addL_smulL (c d : α) (xs : List α) : addL (smulL c xs) (smulL d xs) = smulL (c + d) xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]; grind

/-! ## The product of Aₙ -/

/-- `mulV r s v w` = (r + Σ v_m e_m)(s + Σ w_m e_m) as (real part, vector part). New lowest unit at the head.
Lists of unequal length are not a pair from one Aₙ; that case returns a junk value and no theorem uses it. -/
def mulV (r s : α) : List α → List α → α × List α
  | [], [] => (r * s, [])
  | a :: xs, b :: ys =>
      let p := mulV r s xs ys
      (p.1 - a * b, (r * b + a * s - b * sumL xs) :: addL p.2 (smulL a ys))
  | _, _ => (r * s, [])

@[simp] theorem mulV_nil (r s : α) : mulV r s [] [] = (r * s, []) := rfl
@[simp] theorem mulV_cons (r s a b : α) (xs ys : List α) :
    mulV r s (a :: xs) (b :: ys) =
      ((mulV r s xs ys).1 - a * b,
       (r * b + a * s - b * sumL xs) :: addL (mulV r s xs ys).2 (smulL a ys)) := rfl

theorem length_mulV (r s : α) (xs ys : List α) (h : xs.length = ys.length) :
    (mulV r s xs ys).2.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih => cases ys with
    | nil => simp at h
    | cons b ys =>
      simp at h
      simp only [mulV_cons, List.length_cons]
      rw [length_addL _ _ (by rw [ih ys h, length_smulL]; exact h), ih ys h]

/-! ## The product is the rule: units, basis table (every n) -/

/-- `unitL n a` = the vector of e_{a+1} in Aₙ (0-indexed). -/
def unitL : Nat → Nat → List α
  | 0, _ => []
  | n + 1, 0 => 1 :: zeros n
  | n + 1, a + 1 => 0 :: unitL n a

@[simp] theorem unitL_zero (a : Nat) : (unitL 0 a : List α) = [] := rfl
@[simp] theorem unitL_succ_zero (n : Nat) : (unitL (n + 1) 0 : List α) = 1 :: zeros n := rfl
@[simp] theorem unitL_succ_succ (n a : Nat) : (unitL (n + 1) (a + 1) : List α) = 0 :: unitL n a := rfl

theorem length_unitL (n a : Nat) : (unitL n a : List α).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => cases a <;> simp [ih, length_zeros]

theorem sumL_unitL (n a : Nat) (h : a < n) : sumL (unitL n a : List α) = 1 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih => cases a with
    | zero => simp [sumL_zeros]; grind
    | succ a => simp [ih a (by omega)]; grind

/-- 0 · anything = 0 (the left factor is the zero vector with real part 0). -/
theorem mulV_zero_left (s : α) (n : Nat) (w : List α) (h : w.length = n) :
    mulV 0 s (zeros n) w = (0, zeros n) := by
  induction n generalizing w with
  | zero => cases w <;> simp_all; grind
  | succ n ih => cases w with
    | nil => simp at h
    | cons b w =>
      simp at h; simp only [zeros_succ, mulV_cons, ih w h, sumL_zeros, smulL_zero, h,
        addL_zeros_left n (zeros n) (length_zeros n)]
      simp; grind

theorem mulV_zero_right (r : α) (n : Nat) (v : List α) (h : v.length = n) :
    mulV r 0 v (zeros n) = (0, zeros n) := by
  induction n generalizing v with
  | zero => cases v <;> simp_all; grind
  | succ n ih => cases v with
    | nil => simp at h
    | cons a v =>
      simp at h; simp only [zeros_succ, mulV_cons, ih v h, smulL_zeros, addL_zeros_left n (zeros n) (length_zeros n)]
      simp; grind

/-- 1 is a left identity. -/
theorem one_mul (s : α) (n : Nat) (w : List α) (h : w.length = n) : mulV 1 s (zeros n) w = (s, w) := by
  induction n generalizing w with
  | zero => cases w <;> simp_all; grind
  | succ n ih => cases w with
    | nil => simp at h
    | cons b w =>
      simp at h; simp only [zeros_succ, mulV_cons, ih w h, sumL_zeros, smulL_zero, addL_zeros_right w.length w rfl]
      simp; grind

/-- 1 is a right identity. -/
theorem mul_one (r : α) (n : Nat) (v : List α) (h : v.length = n) : mulV r 1 v (zeros n) = (r, v) := by
  induction n generalizing v with
  | zero => cases v <;> simp_all; grind
  | succ n ih => cases v with
    | nil => simp at h
    | cons a v =>
      simp at h; simp only [zeros_succ, mulV_cons, ih v h, smulL_zeros, addL_zeros_right n v h]
      simp; grind

/-- The rule, diagonal: e_a² = −1. -/
theorem table_diag (n a : Nat) (h : a < n) : mulV 0 0 (unitL n a) (unitL n a) = ((-1 : α), zeros n) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih => cases a with
    | zero =>
      simp only [unitL_succ_zero, mulV_cons, mulV_zero_left _ n _ (length_zeros n), sumL_zeros, smulL_one,
        addL_zeros_left _ _ (length_zeros n), zeros_succ]
      simp; constructor <;> grind
    | succ a =>
      simp only [unitL_succ_succ, mulV_cons, ih a (by omega), smulL_zero, length_unitL,
        addL_zeros_left _ _ (length_zeros n), zeros_succ]
      simp; constructor <;> grind

/-- The rule, a < b: e_a e_b = +e_b. -/
theorem table_lt (n a b : Nat) (hab : a < b) (hb : b < n) :
    mulV 0 0 (unitL n a) (unitL n b) = ((0 : α), unitL n b) := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih => cases b with
    | zero => omega
    | succ b => cases a with
      | zero =>
        simp only [unitL_succ_zero, unitL_succ_succ, mulV_cons, mulV_zero_left _ n _ (length_unitL n b),
          sumL_zeros, smulL_one, addL_zeros_left _ _ (length_unitL n b)]
        simp; constructor <;> grind
      | succ a =>
        simp only [unitL_succ_succ, mulV_cons, ih a b (by omega) (by omega), smulL_zero, length_unitL]
        rw [addL_zeros_right _ _ (length_unitL n b)]
        simp; constructor <;> grind

/-- The rule, a > b: e_a e_b = −e_b. -/
theorem table_gt (n a b : Nat) (hab : b < a) (ha : a < n) :
    mulV 0 0 (unitL n a) (unitL n b) = ((0 : α), smulL (-1) (unitL n b)) := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih => cases a with
    | zero => omega
    | succ a => cases b with
      | zero =>
        simp only [unitL_succ_zero, unitL_succ_succ, mulV_cons, mulV_zero_right _ n _ (length_unitL n a),
          sumL_unitL n a (by omega), smulL_zeros, addL_zeros_left _ _ (length_zeros n), smulL_cons]
        simp; constructor <;> grind
      | succ b =>
        simp only [unitL_succ_succ, mulV_cons, ih a b (by omega) (by omega), smulL_zero, length_unitL,
          smulL_cons]
        rw [addL_zeros_right n (smulL (-1) (unitL n b)) (by rw [length_smulL, length_unitL])]
        simp; constructor <;> grind

/-! ## Bilinearity (equal lengths) -/

theorem addL_swap4 (a b c d : List α) : addL (addL a b) (addL c d) = addL (addL a c) (addL b d) := by
  rw [addL_assoc, ← addL_assoc b, addL_comm b c, addL_assoc c, ← addL_assoc]

theorem mul_add_left (r r' s : α) (v v' w : List α) (h1 : v.length = w.length) (h2 : v'.length = w.length) :
    mulV (r + r') s (addL v v') w =
      ((mulV r s v w).1 + (mulV r' s v' w).1, addL (mulV r s v w).2 (mulV r' s v' w).2) := by
  induction w generalizing v v' with
  | nil => cases v <;> cases v' <;> simp_all; grind
  | cons b w ih => cases v with
    | nil => simp at h1
    | cons a v => cases v' with
      | nil => simp at h2
      | cons a' v' =>
        simp at h1 h2
        simp only [addL_cons, mulV_cons, ih v v' h1 h2, sumL_addL v v' (by omega)]
        rw [addL_swap4, addL_smulL]
        simp; constructor <;> grind

theorem mul_add_right (r s s' : α) (v w w' : List α) (h1 : v.length = w.length) (h2 : v.length = w'.length) :
    mulV r (s + s') v (addL w w') =
      ((mulV r s v w).1 + (mulV r s' v w').1, addL (mulV r s v w).2 (mulV r s' v w').2) := by
  induction v generalizing w w' with
  | nil => cases w <;> cases w' <;> simp_all; grind
  | cons a v ih => cases w with
    | nil => simp at h1
    | cons b w => cases w' with
      | nil => simp at h2
      | cons b' w' =>
        simp at h1 h2
        simp only [addL_cons, mulV_cons, ih w w' h1 h2, smulL_addL]
        rw [addL_swap4]
        simp; constructor <;> grind

theorem mul_smul_left (c r s : α) (v w : List α) (h : v.length = w.length) :
    mulV (c * r) s (smulL c v) w = (c * (mulV r s v w).1, smulL c (mulV r s v w).2) := by
  induction w generalizing v with
  | nil => cases v <;> simp_all; grind
  | cons b w ih => cases v with
    | nil => simp at h
    | cons a v =>
      simp at h
      simp only [smulL_cons, mulV_cons, ih v h, sumL_smulL, smulL_addL, smulL_smulL]
      simp; constructor <;> grind

theorem mul_smul_right (c r s : α) (v w : List α) (h : v.length = w.length) :
    mulV r (c * s) v (smulL c w) = (c * (mulV r s v w).1, smulL c (mulV r s v w).2) := by
  induction v generalizing w with
  | nil => cases w <;> simp_all; grind
  | cons a v ih => cases w with
    | nil => simp at h
    | cons b w =>
      simp at h
      simp only [smulL_cons, mulV_cons, ih w h, smulL_addL, smulL_smulL]
      refine Prod.ext ?_ ?_
      · simp; grind
      · simp; constructor
        · grind
        · congr 2; grind

/-! ## Step 2: the closed form of the square -/

/-- `qv r h v`: entry m is c_m·(2r + H_m − T_m), with H_m = h + (sum before m), T_m = sum after m. -/
def qv (r : α) : α → List α → List α
  | _, [] => []
  | h, a :: xs => a * (r + r + h - sumL xs) :: qv r (h + a) xs

@[simp] theorem qv_nil (r h : α) : qv r h [] = [] := rfl
@[simp] theorem qv_cons (r h a : α) (xs : List α) :
    qv r h (a :: xs) = a * (r + r + h - sumL xs) :: qv r (h + a) xs := rfl

theorem qv_shift (r h a : α) (xs : List α) : addL (qv r h xs) (smulL a xs) = qv r (h + a) xs := by
  induction xs generalizing h with
  | nil => simp
  | cons x xs ih =>
    simp only [qv_cons, smulL_cons, addL_cons, ih]
    have e : h + x + a = h + a + x := by grind
    rw [e]; simp; grind

/-- **Step 2.** x² = (r² − Σc²) + Σ c_m (2r + H_m − T_m) e_m. -/
theorem sq_closed (r : α) (v : List α) : mulV r r v v = (r * r - sumsq v, qv r 0 v) := by
  induction v with
  | nil => simp; grind
  | cons a xs ih =>
    simp only [mulV_cons, ih, qv_shift, sumsq_cons, qv_cons, Prod.mk.injEq, List.cons.injEq, and_true]
    constructor <;> grind

/-- span{1, x} is closed: x² = p·1 + q·x. With 1·x = x·1 = x (`one_mul`, `mul_one`) and bilinearity,
this is the same as span{1, x} being a subalgebra (the letter's step 1). -/
def closedPlane (r : α) (v : List α) : Prop := ∃ p q : α, mulV r r v v = (p + q * r, smulL q v)

theorem qv_real_iff (r h q : α) (v : List α) : qv r h v = smulL q v ↔ qv 0 h v = smulL (q - (r + r)) v := by
  induction v generalizing h with
  | nil => simp
  | cons a xs ih =>
    simp only [qv_cons, smulL_cons, List.cons.injEq, ih]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by grind, h2⟩

/-- Step 1: the real part of x does not matter; only its vector part's square does. -/
theorem closedPlane_iff (r : α) (v : List α) : closedPlane r v ↔ ∃ b, qv 0 0 v = smulL b v := by
  unfold closedPlane
  constructor
  · rintro ⟨p, q, e⟩
    rw [sq_closed] at e
    exact ⟨q - (r + r), (qv_real_iff r 0 q v).1 (Prod.mk.inj e).2⟩
  · rintro ⟨b, e⟩
    refine ⟨r * r - sumsq v - (b + (r + r)) * r, b + (r + r), ?_⟩
    rw [sq_closed]
    refine Prod.ext (by simp; grind) ?_
    simp only
    rw [qv_real_iff]
    have : b + (r + r) - (r + r) = b := by grind
    rw [this]; exact e

/-! ## Step 3: closed ⟺ Q constant on the support ⟺ the prefix-sum test ⟺ alternating -/

/-- Q_m = λ wherever c_m ≠ 0 (Q_m = H_m − T_m, with the head sum h carried along). -/
def closedQ (b : α) : α → List α → Prop
  | _, [] => True
  | h, a :: xs => (a = 0 ∨ h - sumL xs = b) ∧ closedQ b (h + a) xs

/-- The prefix-sum form: 2·H_m + c_m = K wherever c_m ≠ 0. -/
def closedK (K : α) : α → List α → Prop
  | _, [] => True
  | h, a :: xs => (a = 0 ∨ h + h + a = K) ∧ closedK K (h + a) xs

theorem Q_imp_qv (b h : α) (v : List α) (c : closedQ b h v) : qv 0 h v = smulL b v := by
  induction v generalizing h with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨c1, c2⟩ := c
    simp only [qv_cons, smulL_cons, ih _ c2, List.cons.injEq, and_true]
    rcases c1 with c1 | c1 <;> grind

theorem Q_to_K (b h K : α) (v : List α) (c : closedQ b h v) (hK : K = b + h + sumL v) : closedK K h v := by
  induction v generalizing h with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨c1, c2⟩ := c
    refine ⟨?_, ih (h + a) c2 (by simp at hK; grind)⟩
    rcases c1 with c1 | c1
    · exact Or.inl c1
    · right; simp at hK; grind

theorem K_to_Q (b h K : α) (v : List α) (c : closedK K h v) (hK : K = b + h + sumL v) : closedQ b h v := by
  induction v generalizing h with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨c1, c2⟩ := c
    refine ⟨?_, ih (h + a) c2 (by simp at hK; grind)⟩
    rcases c1 with c1 | c1
    · exact Or.inl c1
    · right; simp at hK; grind

/-- The alternating vector on a subset S (a list of booleans, lowest rank first); `neg` = the next sign is −. -/
def altVec : Bool → List Bool → List α
  | _, [] => []
  | neg, false :: S => 0 :: altVec neg S
  | neg, true :: S => (if neg then -1 else 1) :: altVec (!neg) S

/-- u_S = e_{a₁} − e_{a₂} + e_{a₃} − … -/
def uS (S : List Bool) : List α := altVec false S

@[simp] theorem altVec_nil (neg : Bool) : (altVec neg [] : List α) = [] := rfl
@[simp] theorem altVec_false (neg : Bool) (S : List Bool) :
    (altVec neg (false :: S) : List α) = 0 :: altVec neg S := rfl
@[simp] theorem altVec_true (neg : Bool) (S : List Bool) :
    (altVec neg (true :: S) : List α) = (if neg then -1 else 1) :: altVec (!neg) S := rfl

theorem length_altVec (neg : Bool) (S : List Bool) : (altVec neg S : List α).length = S.length := by
  induction S generalizing neg with
  | nil => rfl
  | cons s S ih => cases s <;> simp [ih]

/-- Reading the alternation off the prefix-sum test. No field needed. -/
theorem K_alt (κ : α) (neg : Bool) (v : List α) (c : closedK κ (if neg then κ else 0) v) :
    ∃ S : List Bool, v = smulL κ (altVec neg S) := by
  induction v generalizing neg with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨c1, c2⟩ := c
    by_cases ha : a = 0
    · subst ha
      have e : (if neg then κ else 0) + 0 = (if neg then κ else 0) := by grind
      rw [e] at c2
      obtain ⟨S, hS⟩ := ih neg c2
      exact ⟨false :: S, by simp [hS]; grind⟩
    · have c1 : (if neg then κ else 0) + (if neg then κ else 0) + a = κ := c1.resolve_left ha
      cases neg with
      | false =>
        simp at c1
        have e : (0 : α) + a = κ := by grind
        simp only [Bool.false_eq_true, ite_false] at c2
        rw [e] at c2
        obtain ⟨S, hS⟩ := ih true (by simpa using c2)
        exact ⟨true :: S, by simp [hS]; grind⟩
      | true =>
        simp at c1
        have e : κ + a = 0 := by grind
        simp only [ite_true] at c2
        rw [e] at c2
        obtain ⟨S, hS⟩ := ih false (by simpa using c2)
        exact ⟨true :: S, by simp [hS]; grind⟩

theorem alt_K (κ : α) (neg : Bool) (S : List Bool) :
    closedK κ (if neg then κ else 0) (smulL κ (altVec neg S)) := by
  induction S generalizing neg with
  | nil => trivial
  | cons s S ih =>
    cases s with
    | false =>
      refine ⟨Or.inl (by grind), ?_⟩
      have e : (if neg then κ else 0) + κ * 0 = (if neg then κ else 0) := by grind
      rw [e]; exact ih neg
    | true =>
      cases neg with
      | false =>
        refine ⟨Or.inr (by simp; grind), ?_⟩
        have e : (if false = true then κ else 0) + κ * (if false = true then -1 else 1) =
            (if (!false) = true then κ else 0) := by simp; grind
        rw [e]; exact ih true
      | true =>
        refine ⟨Or.inr (by simp; grind), ?_⟩
        have e : (if true = true then κ else 0) + κ * (if true = true then -1 else 1) =
            (if (!true) = true then κ else 0) := by simp; grind
        rw [e]; exact ih false

/-- **The closed directions are the alternating ones (⇐, any commutative ring).** -/
theorem uS_closed (r κ : α) (S : List Bool) : closedPlane r (smulL κ (uS S)) := by
  rw [closedPlane_iff]
  refine ⟨κ - sumL (smulL κ (uS S)), Q_imp_qv _ 0 _ (K_to_Q _ 0 κ _ ?_ (by grind))⟩
  have := alt_K κ false S
  simpa [uS] using this

/-! ## u_S² and the sheared root -/

/-- k = |S| as a ring element. -/
def cnt : List Bool → α
  | [] => 0
  | true :: S => 1 + cnt S
  | false :: S => cnt S

/-- k mod 2 as a ring element. -/
def par : List Bool → α
  | [] => 0
  | true :: S => 1 - par S
  | false :: S => par S

theorem par_eq (S : List Bool) : (par S : α) = if S.count true % 2 = 1 then 1 else 0 := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    cases s with
    | false => simp [par, ih]
    | true =>
      simp only [par, ih, List.count_cons_self]
      by_cases h : S.count true % 2 = 1
      · have : (S.count true + 1) % 2 = 0 := by omega
        simp [h, this]; grind
      · have : (S.count true + 1) % 2 = 1 := by omega
        simp [h, this]; grind

theorem sumsq_altVec (neg : Bool) (S : List Bool) : sumsq (altVec neg S : List α) = cnt S := by
  induction S generalizing neg with
  | nil => rfl
  | cons s S ih => cases s <;> cases neg <;> simp [ih, cnt] <;> grind

theorem sumL_altVec (neg : Bool) (S : List Bool) :
    sumL (altVec neg S : List α) = if neg then -par S else par S := by
  induction S generalizing neg with
  | nil => cases neg <;> simp [par] <;> grind
  | cons s S ih => cases s <;> cases neg <;> simp [ih, par] <;> grind

theorem qv_altVec (neg : Bool) (S : List Bool) :
    qv 0 (if neg then 1 else 0) (altVec neg S : List α) =
      smulL (1 - ((if neg then 1 else 0) + sumL (altVec neg S))) (altVec neg S) := by
  induction S generalizing neg with
  | nil => simp
  | cons s S ih =>
    cases s with
    | false =>
      simp only [altVec_false, qv_cons, smulL_cons, sumL_cons]
      have e : (if neg then (1 : α) else 0) + 0 = if neg then 1 else 0 := by grind
      rw [e, ih neg]
      simp only [List.cons.injEq]; constructor
      · grind
      · congr 1; grind
    | true =>
      cases neg with
      | false =>
        simp only [altVec_true, qv_cons, smulL_cons, sumL_cons, Bool.false_eq_true, ite_false, Bool.not_false]
        have e : (0 : α) + 1 = 1 := by grind
        have ih' := ih true
        simp only [ite_true] at ih'
        rw [e, ih']
        simp only [List.cons.injEq]; constructor
        · grind
        · congr 1; grind
      | true =>
        simp only [altVec_true, qv_cons, smulL_cons, sumL_cons, ite_true, Bool.not_true]
        have e : (1 : α) + -1 = 0 := by grind
        have ih' := ih false
        simp only [Bool.false_eq_true, ite_false] at ih'
        rw [e, ih']
        simp only [List.cons.injEq]; constructor
        · grind
        · congr 1; grind

/-- **u_S² = −k + λ·u_S, with λ = 1 − (k mod 2):** λ = 0 for odd k, λ = 1 for even k. -/
theorem uS_sq (S : List Bool) :
    mulV 0 0 (uS S) (uS S) = ((-cnt S : α), smulL (1 - par S) (uS S)) := by
  rw [sq_closed]
  have h := qv_altVec (α := α) false S
  simp only [Bool.false_eq_true, ite_false, sumL_altVec] at h
  refine Prod.ext ?_ ?_
  · simp [uS, sumsq_altVec]; grind
  · simp only [uS]; rw [h]; congr 1; grind

theorem sumsq_smulL (c : α) (v : List α) : sumsq (smulL c v) = c * c * sumsq v := by
  induction v with
  | nil => simp; grind
  | cons a v ih => simp [ih]; grind

theorem qv_smulL (c h : α) (v : List α) : qv 0 (c * h) (smulL c v) = smulL (c * c) (qv 0 h v) := by
  induction v generalizing h with
  | nil => simp
  | cons a v ih =>
    simp only [smulL_cons, qv_cons, sumL_smulL]
    have e : c * h + c * a = c * (h + a) := by grind
    rw [e, ih]; simp only [List.cons.injEq, and_true]; grind

theorem qv_split (r h : α) (v : List α) : qv r h v = addL (qv 0 h v) (smulL (r + r) v) := by
  induction v generalizing h with
  | nil => simp
  | cons a v ih => simp only [qv_cons, smulL_cons, addL_cons, ih, List.cons.injEq, and_true]; grind

/-- **The sheared root (k even):** (2u_S − 1)² = −(4k − 1), with no vector part left. -/
theorem sheared_root (S : List Bool) (hk : (par S : α) = 0) :
    mulV (-1) (-1) (smulL 2 (uS S)) (smulL 2 (uS S)) = ((1 - 4 * cnt S : α), smulL 0 (uS S)) := by
  rw [sq_closed]
  refine Prod.ext ?_ ?_
  · simp only [sumsq_smulL, uS, sumsq_altVec]; grind
  · simp only
    rw [qv_split]
    have h := uS_sq (α := α) S
    rw [sq_closed] at h
    have hq : qv 0 0 (uS S : List α) = smulL 1 (uS S) := by
      have := (Prod.mk.inj h).2; rw [this, hk]; congr 1; grind
    have h4 := qv_smulL (2 : α) 0 (uS S)
    rw [show (2 : α) * 0 = 0 by grind, hq, smulL_smulL] at h4
    rw [h4, smulL_smulL, addL_smulL]
    congr 1; grind

/-! ## Different subsets, different planes -/

/-- Two non-zero multiples of alternating vectors on equally long subsets agree only if the subsets agree. -/
theorem planes_distinct (κ κ' : α) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) (neg : Bool) (S S' : List Bool)
    (hl : S.length = S'.length) (e : smulL κ (altVec neg S) = smulL κ' (altVec neg S')) : S = S' := by
  induction S generalizing S' neg with
  | nil => cases S' <;> simp_all
  | cons s S ih =>
    cases S' with
    | nil => simp at hl
    | cons s' S' =>
      simp at hl
      cases s <;> cases s' <;> cases neg <;>
        simp only [altVec_false, altVec_true, smulL_cons, List.cons.injEq, Bool.not_true, Bool.not_false,
          ite_true, ite_false, Bool.false_eq_true] at e
      all_goals first
        | (rw [ih _ S' hl e.2])
        | (exfalso; have e1 := e.1; grind)

/-- For non-empty S and κ ≠ 0, κ·u_S is not the zero vector: span{1, κu_S} really is two-dimensional. -/
theorem uS_ne_zero (κ : α) (hκ : κ ≠ 0) (neg : Bool) (S : List Bool) (hS : S.any id = true) :
    smulL κ (altVec neg S) ≠ zeros S.length := by
  induction S generalizing neg with
  | nil => simp at hS
  | cons s S ih =>
    cases s with
    | false =>
      simp only [List.any_cons, id, Bool.false_or] at hS
      intro e; simp only [altVec_false, smulL_cons, List.length_cons, zeros_succ, List.cons.injEq] at e
      exact ih neg hS e.2
    | true =>
      intro e; simp only [altVec_true, smulL_cons, List.length_cons, zeros_succ, List.cons.injEq] at e
      cases neg <;> simp at e <;> grind

end ring

/-! ## The field: closed ⟹ alternating (cancelling c_m ≠ 0 needs a field) -/

section field
variable {α : Type} [Lean.Grind.Field α]

theorem qv_imp_Q (b h : α) (v : List α) (e : qv 0 h v = smulL b v) : closedQ b h v := by
  induction v generalizing h with
  | nil => trivial
  | cons a xs ih =>
    simp only [qv_cons, smulL_cons, List.cons.injEq] at e
    refine ⟨?_, ih _ e.2⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    · right; have := e.1; grind

/-- **Step 3, at every rank.** span{1, x} is closed ⟺ the vector part of x is κ·u_S. -/
theorem plane_iff (r : α) (v : List α) : closedPlane r v ↔ ∃ (κ : α) (S : List Bool), v = smulL κ (uS S) := by
  constructor
  · intro hc
    obtain ⟨b, e⟩ := (closedPlane_iff r v).1 hc
    have hQ := qv_imp_Q b 0 v e
    have hK := Q_to_K b 0 (b + 0 + sumL v) v hQ rfl
    obtain ⟨S, hS⟩ := K_alt (b + 0 + sumL v) false v (by simpa using hK)
    exact ⟨_, S, hS⟩
  · rintro ⟨κ, S, rfl⟩
    exact uS_closed r κ S

end field

/-- Control, rank 2: the same-sign direction i + j is NOT closed, for any b ((i + j)² = −2 − i + j). -/
theorem same_sign_not_closed : ¬ ∃ b : Int, qv 0 0 [1, 1] = smulL b [(1 : Int), 1] := by
  rintro ⟨b, h⟩
  simp only [qv_cons, qv_nil, sumL_cons, sumL_nil, smulL_cons, smulL_nil, List.cons.injEq, and_true] at h
  grind

/-! ## The count: 2ⁿ − 1 non-empty subsets -/

def subsets : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (subsets n).map (true :: ·) ++ (subsets n).map (false :: ·)

theorem length_subsets (n : Nat) : (subsets n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [subsets, ih]; omega

theorem mem_subsets (n : Nat) (S : List Bool) (h : S.length = n) : S ∈ subsets n := by
  induction n generalizing S with
  | zero => cases S <;> simp_all [subsets]
  | succ n ih => cases S with
    | nil => simp at h
    | cons s S => simp at h; cases s <;> simp [subsets, ih S h]

theorem nodup_subsets (n : Nat) : (subsets n).Nodup := by
  induction n with
  | zero => simp [subsets]
  | succ n ih =>
    simp only [subsets]
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (fun a b h e => h (by simpa using e)) ih
    · exact List.Pairwise.map _ (fun a b h e => h (by simpa using e)) ih
    · intro a ha b hb; simp at ha hb; obtain ⟨x, _, rfl⟩ := ha; obtain ⟨y, _, rfl⟩ := hb; simp

/-- **2ⁿ − 1:** the subsets of {1..n} that contain at least one unit. -/
theorem nonempty_count (n : Nat) : ((subsets n).filter (fun S => S.any id)).length = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [subsets, List.filter_append, List.length_append, List.filter_map]
    have h1 : ((subsets n).filter ((fun S => S.any id) ∘ (true :: ·))).length = 2 ^ n := by
      have : ((fun S : List Bool => S.any id) ∘ (true :: ·)) = fun _ => true := by funext S; simp
      rw [this, List.filter_eq_self.2 (by simp), length_subsets]
    have h2 : ((subsets n).filter ((fun S => S.any id) ∘ (false :: ·))).length = 2 ^ n - 1 := by
      have : ((fun S : List Bool => S.any id) ∘ (false :: ·)) = fun S => S.any id := by funext S; simp
      rw [this, ih]
    simp only [List.length_map, h1, h2]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

end BN

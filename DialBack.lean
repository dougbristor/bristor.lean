-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The dial t on every sign rule: every rule of the shape has the map (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after DialShape.lean, and is its other half. K is a set of p units, θ_ab = ±1 the signs, t the dial, p t² = 4.

  * `shapeL`           the map: e_a ↦ e_a on K, e_y ↦ 2/t − Σ_{a in K} θ_ay e_a − e_y off K. It is linear and its own inverse (`shapeL_twice`), and the real parts are 0 on K and 2/t off K (`shapeL_re`)
  * `turned`           the rule it lands in: the same with K, turned round between the others
  * `shape_many_back`  K has + both ways with everything and the others are antisymmetric: the map keeps squares, for every p
  * `shape_one_back`   t² = 4, K one unit between two antisymmetric rules: the map keeps squares
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {t : α} {θ : Fin n → Fin n → α} {K : Fin n → Bool}

/-- The rule on the other side: the same towards and from K, turned round between the others. -/
def turned (θ : Fin n → Fin n → α) (K : Fin n → Bool) (a b : Fin n) : α := if K b then 1 else if K a then θ a b else θ b a

/-- 1 off K, 0 on K. -/
def offK (K : Fin n → Bool) (a : Fin n) : α := if K a then 0 else 1

/-- The map: e_a ↦ e_a on K, and e_y ↦ 2/t − Σ_{a in K} θ_ay e_a − e_y off K. -/
def shapeL (t : α) (θ : Fin n → Fin n → α) (K : Fin n → Bool) (x : A α n) : A α n :=
  ⟨x.r + 2 * t⁻¹ * fsum (fun y => offK K y * x.v y), fun d => if K d then x.v d - fsum (fun y => offK K y * (θ d y * x.v y)) else -(x.v d)⟩

theorem offK_t {a : Fin n} (h : K a = true) : (offK K a : α) = 0 := by simp [offK, h]
theorem offK_f {a : Fin n} (h : K a = false) : (offK K a : α) = 1 := by simp [offK, h]

theorem shapeL_M (x : A α n) (g : Fin n → α) : fsum (fun y => offK K y * (g y * (shapeL t θ K x).v y)) = -(fsum (fun y => offK K y * (g y * x.v y))) := by
  have : (fun y => offK K y * (g y * (shapeL t θ K x).v y)) = fun y => (-1) * (offK K y * (g y * x.v y)) := by
    funext y; cases h : K y
    · rw [offK_f h]; simp only [shapeL, h]; simp; grind
    · rw [offK_t h]; grind
  rw [this, fsum_mul]; grind
theorem shapeL_M1 (x : A α n) : fsum (fun y => offK K y * (shapeL t θ K x).v y) = -(fsum (fun y => offK K y * x.v y)) := by
  have := shapeL_M (t := t) (θ := θ) (K := K) x (fun _ => 1); simp only [Semiring.one_mul] at this; exact this

/-- It is its own inverse, and linear. -/
theorem shapeL_twice (x : A α n) : shapeL t θ K (shapeL t θ K x) = x := by
  apply A.ext'
  · show (shapeL t θ K x).r + 2 * t⁻¹ * fsum (fun y => offK K y * (shapeL t θ K x).v y) = x.r
    rw [shapeL_M1]; simp only [shapeL]; grind
  · intro d; show (if K d then (shapeL t θ K x).v d - fsum (fun y => offK K y * (θ d y * (shapeL t θ K x).v y)) else -((shapeL t θ K x).v d)) = x.v d
    rw [shapeL_M]; cases h : K d <;> simp only [shapeL, h] <;> simp <;> grind
theorem shapeL_add (x y : A α n) : shapeL t θ K (add x y) = add (shapeL t θ K x) (shapeL t θ K y) := by
  have e : ∀ g : Fin n → α, fsum (fun a => offK K a * (g a * (x.v a + y.v a))) = fsum (fun a => offK K a * (g a * x.v a)) + fsum (fun a => offK K a * (g a * y.v a)) := by
    intro g; rw [← fsum_add]; congr 1; funext a; grind
  have e1 : fsum (fun a => offK K a * (x.v a + y.v a)) = fsum (fun a => offK K a * x.v a) + fsum (fun a => offK K a * y.v a) := by rw [← fsum_add]; congr 1; funext a; grind
  apply A.ext'
  · simp only [shapeL, AN.add]; rw [e1]; grind
  · intro d; simp only [shapeL, AN.add]; rw [e]; split <;> grind
theorem shapeL_smul (c : α) (x : A α n) : shapeL t θ K (smul c x) = smul c (shapeL t θ K x) := by
  have e : ∀ g : Fin n → α, fsum (fun a => offK K a * (g a * (c * x.v a))) = c * fsum (fun a => offK K a * (g a * x.v a)) := by
    intro g; rw [← fsum_mul]; congr 1; funext a; grind
  have e1 : fsum (fun a => offK K a * (c * x.v a)) = c * fsum (fun a => offK K a * x.v a) := by rw [← fsum_mul]; congr 1; funext a; grind
  apply A.ext'
  · simp only [shapeL, AN.smul]; rw [e1]; grind
  · intro d; simp only [shapeL, AN.smul]; rw [e]; split <;> grind

/-- What the others pull on d. -/
def muO (θ : Fin n → Fin n → α) (K : Fin n → Bool) (v : Fin n → α) (d : Fin n) : α := fsum (fun a => if a = d then 0 else offK K a * (θ a d * v a))

theorem cross_t (θ : Fin n → Fin n → α) (x : A α n) (d : Fin n) : cross (fun a b => θ a b * t) x d = t * fsum (fun a => if a = d then 0 else θ a d * x.v a) := by
  unfold cross; rw [← fsum_mul]; congr 1; funext a; by_cases h : a = d
  · simp [h]; try grind
  · rw [ite_eq_right h, ite_eq_right (fun j => h (Fin.ext j))]; grind

/-- Σ over the others of g_d v_d · (pull of the others on d) is 0 when g_d θ_ad is antisymmetric. -/
theorem muO_zero (v g : Fin n → α) (h : ∀ a d, a ≠ d → K a = false → K d = false → g d * θ a d + g a * θ d a = 0) : fsum (fun d => offK K d * (g d * v d) * muO θ K v d) = 0 := by
  have e : (fun d => offK K d * (g d * v d) * muO θ K v d) = fun d => fsum (fun a => if a = d then 0 else (offK K d * offK K a) * ((g d * θ a d) * (v a * v d))) := by
    funext d; unfold muO; rw [← fsum_mul]; congr 1; funext a; by_cases j : a = d
    · simp [j]; try grind
    · rw [ite_eq_right j, ite_eq_right j]; grind
  rw [e]; refine fsum_anti (fun a d => (offK K d * offK K a) * ((g d * θ a d) * (v a * v d))) (fun a d ne => ?_)
  cases ha : K a
  · cases hd : K d
    · have := h a d ne ha hd; rw [offK_f ha, offK_f hd]; grind
    · rw [offK_t hd]; grind
  · rw [offK_t ha]; grind

/-- **Every rule K_p + M has the map** (p t² = 4, p = the number of units in K, any p ≥ 1): K has + both ways with everything, the others are antisymmetric.
Their entries need not be ±1: any antisymmetric numbers θ_ab will do, so this says more than the sign rules need. -/
theorem shape_many_back (ht : t ≠ 0) (kk : ∀ a b, K b = true → a ≠ b → θ a b = 1 ∧ θ b a = 1) (an : ∀ a b, a ≠ b → K a = false → K b = false → θ a b + θ b a = 0)
    (hp : fsum (fun a => 1 - offK K a) * (t * t) = 4) : SqMap (fun a b => θ a b * t) (fun a b => turned θ K a b * t) (shapeL t θ K) := by
  refine ⟨shapeL_add, shapeL_smul, fun y => ⟨_, shapeL_twice y⟩, fun x => ?_⟩
  have ti : t * t⁻¹ = 1 := by grind
  let v := x.v
  let M := fsum (fun a => offK K a * v a); let S := fsum (fun a => (1 - offK K a) * v a); let p : α := fsum (fun a => 1 - offK K a)
  let Z := fsum (fun a => v a * v a)
  have p4 : p = 4 * (t⁻¹ * t⁻¹) := by
    have : p * ((t * t⁻¹) * (t * t⁻¹)) = (p * (t * t)) * (t⁻¹ * t⁻¹) := by grind
    rw [ti, show p * (t * t) = 4 from hp] at this; grind
  have pt : t * p = 4 * t⁻¹ := by
    have : t * (4 * (t⁻¹ * t⁻¹)) = 4 * ((t * t⁻¹) * t⁻¹) := by grind
    rw [p4, this, ti]; grind
  have tot : fsum v = S + M := by rw [← fsum_add]; congr 1; funext a; grind
  -- on K the sum over the others does not see θ
  have aK : ∀ d, K d = true → fsum (fun y => offK K y * (θ d y * v y)) = M := by
    intro d hd; congr 1; funext y; cases h : K y
    · rw [(kk y d hd (fun j => by rw [j, hd] at h; cases h)).2]; grind
    · rw [offK_t h]; grind
  have w : ∀ d, (shapeL t θ K x).v d = if K d then v d - M else -(v d) := by
    intro d; show (if K d then x.v d - fsum (fun y => offK K y * (θ d y * x.v y)) else -(x.v d)) = _
    cases h : K d
    · rfl
    · simp only [ite_true]; rw [show fsum (fun y => offK K y * (θ d y * x.v y)) = M from aK d h]
  have wr : (shapeL t θ K x).r = x.r + 2 * t⁻¹ * M := rfl
  have cK : ∀ d, K d = true → fsum (fun a => if a = d then 0 else θ a d * v a) = S + M - v d := by
    intro d hd; rw [← tot, fsum_split v d]
    have : (fun a => if a = d then 0 else θ a d * v a) = fun a => if a = d then 0 else v a := by
      funext a; by_cases j : a = d
      · rw [ite_eq_left j, ite_eq_left j]
      · rw [ite_eq_right j, ite_eq_right j, (kk a d hd j).1]; grind
    rw [this]; grind
  have cM : ∀ d, K d = false → fsum (fun a => if a = d then 0 else θ a d * v a) = S + muO θ K v d := by
    intro d hd; unfold muO; rw [← fsum_add]; congr 1; funext a; by_cases j : a = d
    · rw [ite_eq_left j, ite_eq_left j, j, offK_f hd]; grind
    · rw [ite_eq_right j, ite_eq_right j]; cases h : K a
      · rw [offK_f h]; grind
      · rw [offK_t h, (kk d a h (Ne.symm j)).2]; grind
  have S' : fsum (fun a => (1 - offK K a) * (shapeL t θ K x).v a) = S - p * M := by
    have : (fun a => (1 - offK K a) * (shapeL t θ K x).v a) = fun a => (1 - offK K a) * v a + (-M) * (1 - offK K a) := by
      funext a; rw [w]; cases h : K a
      · rw [offK_f h]; grind
      · rw [offK_t h]; simp only [ite_true]; grind
    rw [this, fsum_add, fsum_mul]; show S + -M * p = _; grind
  have tot' : fsum (shapeL t θ K x).v = S - p * M - M := by
    have : fsum (shapeL t θ K x).v = fsum (fun a => (1 - offK K a) * (shapeL t θ K x).v a) + fsum (fun a => offK K a * (shapeL t θ K x).v a) := by rw [← fsum_add]; congr 1; funext a; grind
    rw [this, S', shapeL_M1]; show S - p * M + -M = _; grind
  have cK' : ∀ d, K d = true → fsum (fun a => if a = d then 0 else turned θ K a d * (shapeL t θ K x).v a) = S - p * M - v d := by
    intro d hd
    have a1 := fsum_split (shapeL t θ K x).v d; rw [tot', w d, ite_eq_left hd] at a1
    have : (fun a => if a = d then 0 else turned θ K a d * (shapeL t θ K x).v a) = fun a => if a = d then 0 else (shapeL t θ K x).v a := by
      funext a; by_cases j : a = d
      · rw [ite_eq_left j, ite_eq_left j]
      · rw [ite_eq_right j, ite_eq_right j]; simp only [turned, hd, ite_true]; grind
    rw [this]; grind
  have cM' : ∀ d, K d = false → fsum (fun a => if a = d then 0 else turned θ K a d * (shapeL t θ K x).v a) = S - p * M + muO θ K v d := by
    intro d hd; rw [← S']; unfold muO; rw [← fsum_add]; congr 1; funext a; by_cases j : a = d
    · rw [ite_eq_left j, ite_eq_left j, j, offK_f hd]; grind
    · rw [ite_eq_right j, ite_eq_right j]; cases h : K a
      · have := an a d j h hd
        rw [offK_f h, w a]; simp only [turned, hd, h]; simp; grind
      · rw [offK_t h]; simp only [turned, hd, h]; simp; rw [(kk d a h (Ne.symm j)).2]; grind
  have mz : fsum (fun d => offK K d * v d * muO θ K v d) = 0 := by
    have := muO_zero (θ := θ) (K := K) v (fun _ => 1) (fun a d ne ha hd => by have := an a d ne ha hd; grind)
    simp only [Semiring.one_mul] at this; exact this
  -- the square of x, and the sum of its coordinates off K
  have sv : ∀ d, (mulC (fun a b => θ a b * t) x x).v d = 2 * x.r * v d + v d * (t * fsum (fun a => if a = d then 0 else θ a d * v a)) := by
    intro d; simp only [mulC]; rw [cross_t]; show x.r * v d + v d * x.r + _ = _; grind
  have SM : fsum (fun d => offK K d * (mulC (fun a b => θ a b * t) x x).v d) = 2 * x.r * M + t * (S * M) := by
    have : (fun d => offK K d * (mulC (fun a b => θ a b * t) x x).v d) = fun d => (2 * x.r + t * S) * (offK K d * v d) + t * (offK K d * v d * muO θ K v d) := by
      funext d; rw [sv]; cases h : K d
      · rw [cM d h, offK_f h]; grind
      · rw [offK_t h]; grind
    rw [this, fsum_add, fsum_mul, fsum_mul, mz]; show (2 * x.r + t * S) * M + t * 0 = _; grind
  have SMθ : ∀ d, K d = true → fsum (fun y => offK K y * (θ d y * (mulC (fun a b => θ a b * t) x x).v y)) = 2 * x.r * M + t * (S * M) := by
    intro d hd; rw [← SM]; congr 1; funext y; cases h : K y
    · rw [(kk y d hd (fun j => by rw [j, hd] at h; cases h)).2]; grind
    · rw [offK_t h]; grind
  have Z' : fsum (fun a => (shapeL t θ K x).v a * (shapeL t θ K x).v a) = Z - 2 * (M * S) + p * (M * M) := by
    have : (fun a => (shapeL t θ K x).v a * (shapeL t θ K x).v a) = fun a => v a * v a + ((-2 * M) * ((1 - offK K a) * v a) + (M * M) * (1 - offK K a)) := by
      funext a; rw [w]; cases h : K a
      · rw [offK_f h]; simp; grind
      · rw [offK_t h]; simp only [ite_true]; grind
    rw [this, fsum_add, fsum_add, fsum_mul, fsum_mul]; show Z + (-2 * M * S + M * M * p) = _; grind
  apply A.ext'
  · show (x.r * x.r - Z) + 2 * t⁻¹ * fsum (fun d => offK K d * (mulC (fun a b => θ a b * t) x x).v d) = (shapeL t θ K x).r * (shapeL t θ K x).r - fsum (fun a => (shapeL t θ K x).v a * (shapeL t θ K x).v a)
    rw [SM, Z', wr, p4]
    have : 2 * t⁻¹ * (2 * x.r * M + t * (S * M)) = 4 * t⁻¹ * (x.r * M) + 2 * (t * t⁻¹) * (S * M) := by grind
    rw [this, ti]; grind
  · intro d
    have rhs : (mulC (fun a b => turned θ K a b * t) (shapeL t θ K x) (shapeL t θ K x)).v d = 2 * (x.r + 2 * t⁻¹ * M) * (shapeL t θ K x).v d +
        (shapeL t θ K x).v d * (t * fsum (fun a => if a = d then 0 else turned θ K a d * (shapeL t θ K x).v a)) := by
      simp only [mulC]; rw [cross_t, wr]; grind
    rw [rhs]
    show (if K d then (mulC (fun a b => θ a b * t) x x).v d - fsum (fun y => offK K y * (θ d y * (mulC (fun a b => θ a b * t) x x).v y)) else -((mulC (fun a b => θ a b * t) x x).v d)) = _
    cases h : K d
    · rw [w d, h, cM' d h, sv, cM d h]; simp
      have : t * (S - p * M + muO θ K v d) = t * S - (t * p) * M + t * muO θ K v d := by grind
      rw [this, pt]; grind
    · rw [w d, h, cK' d h, SMθ d h, sv, cK d h]; simp only [ite_true]
      have : t * (S - p * M - v d) = t * S - (t * p) * M - t * v d := by grind
      rw [this, pt]; grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {t : α} {θ : Fin n → Fin n → α} {K : Fin n → Bool}

/-- **Every two-sided rule at t = ±2 has the map:** one unit o, everything has + towards it, and two others y, z have θ_yz + θ_zy = 1 − θ_oy θ_oz: antisymmetric on one side of o, (+,+) across. -/
theorem shape_one_back (t4 : t * t = 4) (o : Fin n) (ho : ∀ a, K a = true ↔ a = o) (sg : ∀ a b, a ≠ b → θ a b * θ a b = 1) (kk : ∀ a, a ≠ o → θ a o = 1)
    (rs : ∀ a b, a ≠ b → a ≠ o → b ≠ o → θ a b + θ b a = 1 - θ o a * θ o b) : SqMap (fun a b => θ a b * t) (fun a b => turned θ K a b * t) (shapeL t θ K) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have ht : t ≠ 0 := by intro j; rw [j] at t4; grind
  refine ⟨shapeL_add, shapeL_smul, fun y => ⟨_, shapeL_twice y⟩, fun x => ?_⟩
  have ti : t * t⁻¹ = 1 := by grind
  have t4i : 4 * t⁻¹ = t := by
    have : (t * t) * t⁻¹ = t * (t * t⁻¹) := by grind
    rw [t4, ti] at this; grind
  have i4 : 4 * (t⁻¹ * t⁻¹) = 1 := by
    have : 4 * (t⁻¹ * t⁻¹) = (4 * t⁻¹) * t⁻¹ := by grind
    rw [this, t4i, ti]
  have Ko : K o = true := (ho o).mpr rfl
  have Kn : ∀ a, a ≠ o → K a = false := by
    intro a h; cases j : K a
    · rfl
    · exact absurd ((ho a).mp j) h
  let v := x.v
  let M := fsum (fun a => offK K a * v a); let A := fsum (fun a => offK K a * (θ o a * v a)); let Z := fsum (fun a => v a * v a)
  have w : ∀ d, d ≠ o → (shapeL t θ K x).v d = -(v d) := fun d hd => by simp only [shapeL, Kn d hd]; simp; rfl
  have wo : (shapeL t θ K x).v o = v o - A := by simp only [shapeL, Ko, ite_true]; rfl
  have wr : (shapeL t θ K x).r = x.r + 2 * t⁻¹ * M := rfl
  have h2 := two_ne (α := α)
  have nK : ∀ a, K a = false → a ≠ o := fun a h j => by rw [j, Ko] at h; cases h
  -- a sum with the term at o taken out
  have out : ∀ g : Fin n → α, fsum g = g o + fsum (fun a => offK K a * g a) := by
    intro g; rw [fsum_split g o]; congr 1; congr 1; funext a; by_cases j : a = o
    · rw [ite_eq_left j, j, offK_t Ko]; grind
    · rw [ite_eq_right j, offK_f (Kn a j)]; grind
  have co : fsum (fun a => if a = o then 0 else θ a o * v a) = M := by
    rw [out]; simp only [ite_true]
    have : (fun a => offK K a * (if a = o then 0 else θ a o * v a)) = fun a => offK K a * v a := by
      funext a; by_cases j : a = o
      · rw [j, offK_t Ko]; grind
      · rw [ite_eq_right j, kk a j]; grind
    rw [this]; show 0 + M = M; grind
  have cd : ∀ d, d ≠ o → fsum (fun a => if a = d then 0 else θ a d * v a) = θ o d * v o + muO θ K v d := by
    intro d hd; rw [out]; unfold muO; rw [ite_eq_right (Ne.symm hd)]; congr 1; congr 1; funext a; by_cases j : a = d
    · rw [ite_eq_left j, ite_eq_left j]; grind
    · rw [ite_eq_right j, ite_eq_right j]
  have co' : fsum (fun a => if a = o then 0 else turned θ K a o * (shapeL t θ K x).v a) = -M := by
    rw [out]; simp only [ite_true]
    have : (fun a => offK K a * (if a = o then 0 else turned θ K a o * (shapeL t θ K x).v a)) = fun a => (-1) * (offK K a * v a) := by
      funext a; by_cases j : a = o
      · rw [j, offK_t Ko]; grind
      · rw [ite_eq_right j, w a j]; simp only [turned, Ko, ite_true]; grind
    rw [this, fsum_mul]; show 0 + -1 * M = -M; grind
  have cd' : ∀ d, d ≠ o → fsum (fun a => if a = d then 0 else turned θ K a d * (shapeL t θ K x).v a) = θ o d * v o - M + muO θ K v d := by
    intro d hd
    have sd := sg o d (Ne.symm hd)
    have e : (fun a => offK K a * (if a = d then 0 else turned θ K a d * (shapeL t θ K x).v a)) = fun a => (-1) * (offK K a * v a) + (θ o d * (offK K a * (θ o a * v a)) + (if a = d then 0 else offK K a * (θ a d * v a))) := by
      funext a; by_cases j : a = o
      · rw [j, offK_t Ko]; split <;> grind
      · by_cases j' : a = d
        · rw [ite_eq_left j', ite_eq_left j', j']
          have : θ o d * (offK K d * (θ o d * v d)) = (θ o d * θ o d) * (offK K d * v d) := by grind
          rw [this, sd]; grind
        · rw [ite_eq_right j', ite_eq_right j', w a j]; simp only [turned, Kn d hd, Kn a j]; simp
          have r := rs a d j' j hd
          have : θ d a = 1 - θ o a * θ o d - θ a d := by grind
          rw [this]; grind
    rw [out, e, fsum_add, fsum_add, fsum_mul, fsum_mul, ite_eq_right (Ne.symm hd), wo]
    show turned θ K o d * (v o - A) + (-1 * M + (θ o d * A + muO θ K v d)) = _
    have : turned θ K o d = θ o d := by simp only [turned, Kn d hd, Ko]; simp
    rw [this]; grind
  -- the others among themselves
  have mz : fsum (fun d => offK K d * (θ o d * v d) * muO θ K v d) = 0 :=
    muO_zero v (fun d => θ o d) (fun a d ne ha hd => by
      have na := nK a ha; have nd := nK d hd
      have := split_alg (sg o d (Ne.symm nd)) (sg o a (Ne.symm na)) (sg a d ne) (sg d a (Ne.symm ne)) (rs a d ne na nd); grind)
  have mm : 2 * fsum (fun d => offK K d * v d * muO θ K v d) = M * M - A * A := by
    have e : ∀ g h : Fin n → α, fsum g * fsum h = fsum (fun d => fsum (fun a => g a * h d)) := fun g h => (fsum_prod g h).symm
    have o1 := fsum_off (fun a d => (offK K a * v a) * (offK K d * v d)); rw [fsum_prod (fun a => offK K a * v a) (fun d => offK K d * v d)] at o1
    have o2 := fsum_off (fun a d => (offK K a * (θ o a * v a)) * (offK K d * (θ o d * v d))); rw [fsum_prod (fun a => offK K a * (θ o a * v a)) (fun d => offK K d * (θ o d * v d))] at o2
    have dg : (fun d => (offK K d * (θ o d * v d)) * (offK K d * (θ o d * v d))) = fun d => (offK K d * v d) * (offK K d * v d) := by
      funext d; cases h : K d
      · have s := sg o d (Ne.symm (nK d h))
        have : (offK K d * (θ o d * v d)) * (offK K d * (θ o d * v d)) = (θ o d * θ o d) * ((offK K d * v d) * (offK K d * v d)) := by grind
        rw [this, s]; grind
      · rw [offK_t h]; grind
    rw [dg] at o2
    let G : Fin n → Fin n → α := fun a d => (offK K a * offK K d) * (θ a d * (v a * v d))
    have g1 : fsum (fun d => offK K d * v d * muO θ K v d) = fsum (fun d => fsum (fun a => if a = d then 0 else G a d)) := by
      congr 1; funext d; unfold muO; rw [← fsum_mul]; congr 1; funext a; by_cases j : a = d
      · simp [j]; try grind
      · rw [ite_eq_right j, ite_eq_right j]; show _ = (offK K a * offK K d) * (θ a d * (v a * v d)); grind
    have g2 := fsum_turned G
    have s : fsum (fun d => fsum (fun a => if a = d then 0 else G a d)) + fsum (fun d => fsum (fun a => if a = d then 0 else G d a)) =
        fsum (fun d => fsum (fun a => if a = d then 0 else (offK K a * v a) * (offK K d * v d))) + (-1) * fsum (fun d => fsum (fun a => if a = d then 0 else (offK K a * (θ o a * v a)) * (offK K d * (θ o d * v d)))) := by
      rw [← fsum_mul, ← fsum_add, ← fsum_add]; congr 1; funext d; rw [← fsum_mul, ← fsum_add, ← fsum_add]; congr 1; funext a; by_cases j : a = d
      · simp [j]; try grind
      · rw [ite_eq_right j, ite_eq_right j, ite_eq_right j, ite_eq_right j]
        show (offK K a * offK K d) * (θ a d * (v a * v d)) + (offK K d * offK K a) * (θ d a * (v d * v a)) = _
        cases ha : K a
        · cases hd : K d
          · have r := rs a d j (nK a ha) (nK d hd)
            have : θ a d = 1 - θ o a * θ o d - θ d a := by grind
            rw [this]; grind
          · rw [offK_t hd]; grind
        · rw [offK_t ha]; grind
    rw [g2, o1, o2] at s; rw [g1]; show 2 * fsum (fun d => fsum (fun a => if a = d then 0 else G a d)) = M * M - A * A; grind
  have sv : ∀ d, (mulC (fun a b => θ a b * t) x x).v d = 2 * x.r * v d + v d * (t * fsum (fun a => if a = d then 0 else θ a d * v a)) := by
    intro d; simp only [mulC]; rw [cross_t]; show x.r * v d + v d * x.r + _ = _; grind
  have SM : fsum (fun d => offK K d * (mulC (fun a b => θ a b * t) x x).v d) = 2 * x.r * M + t * (v o * A) + t * fsum (fun d => offK K d * v d * muO θ K v d) := by
    have : (fun d => offK K d * (mulC (fun a b => θ a b * t) x x).v d) = fun d => (2 * x.r) * (offK K d * v d) + ((t * v o) * (offK K d * (θ o d * v d)) + t * (offK K d * v d * muO θ K v d)) := by
      funext d; rw [sv]; cases h : K d
      · rw [cd d (nK d h)]; grind
      · rw [offK_t h]; grind
    rw [this, fsum_add, fsum_add, fsum_mul, fsum_mul, fsum_mul]; show 2 * x.r * M + (t * v o * A + _) = _; grind
  have SA : fsum (fun d => offK K d * (θ o d * (mulC (fun a b => θ a b * t) x x).v d)) = 2 * x.r * A + t * (v o * M) := by
    have : (fun d => offK K d * (θ o d * (mulC (fun a b => θ a b * t) x x).v d)) = fun d => (2 * x.r) * (offK K d * (θ o d * v d)) + ((t * v o) * (offK K d * v d) + t * (offK K d * (θ o d * v d) * muO θ K v d)) := by
      funext d; rw [sv]; cases h : K d
      · have s := sg o d (Ne.symm (nK d h)); rw [cd d (nK d h)]
        have : θ o d * (2 * x.r * v d + v d * (t * (θ o d * v o + muO θ K v d))) = 2 * x.r * (θ o d * v d) + (θ o d * θ o d) * (t * v o * v d) + t * (θ o d * v d * muO θ K v d) := by grind
        rw [this, s]; grind
      · rw [offK_t h]; grind
    rw [this, fsum_add, fsum_add, fsum_mul, fsum_mul, fsum_mul, mz]; show 2 * x.r * A + (t * v o * M + t * 0) = _; grind
  have Z' : fsum (fun a => (shapeL t θ K x).v a * (shapeL t θ K x).v a) = Z - 2 * (v o * A) + A * A := by
    have e1 := out (fun a => (shapeL t θ K x).v a * (shapeL t θ K x).v a); have e2 := out (fun a => v a * v a)
    have : (fun a => offK K a * ((shapeL t θ K x).v a * (shapeL t θ K x).v a)) = fun a => offK K a * (v a * v a) := by
      funext a; by_cases j : a = o
      · rw [j, offK_t Ko]; grind
      · rw [w a j]; grind
    rw [this, wo] at e1; rw [e1]; show _ = fsum (fun a => v a * v a) - 2 * (v o * A) + A * A; rw [e2]; grind
  apply AN.A.ext'
  · show (x.r * x.r - Z) + 2 * t⁻¹ * fsum (fun d => offK K d * (mulC (fun a b => θ a b * t) x x).v d) = (shapeL t θ K x).r * (shapeL t θ K x).r - fsum (fun a => (shapeL t θ K x).v a * (shapeL t θ K x).v a)
    rw [SM, Z', wr]
    generalize fsum (fun d => offK K d * v d * muO θ K v d) = Q at *
    have e1 : 2 * t⁻¹ * (2 * x.r * M + t * (v o * A) + t * Q) = 4 * t⁻¹ * (x.r * M) + (t * t⁻¹) * (2 * (v o * A) + 2 * Q) := by grind
    have e2 : (x.r + 2 * t⁻¹ * M) * (x.r + 2 * t⁻¹ * M) = x.r * x.r + 4 * t⁻¹ * (x.r * M) + (4 * (t⁻¹ * t⁻¹)) * (M * M) := by grind
    rw [e1, e2, ti, i4, mm]; grind
  · intro d
    have rhs : (mulC (fun a b => turned θ K a b * t) (shapeL t θ K x) (shapeL t θ K x)).v d = 2 * x.r * (shapeL t θ K x).v d + (4 * t⁻¹) * M * (shapeL t θ K x).v d +
        (shapeL t θ K x).v d * (t * fsum (fun a => if a = d then 0 else turned θ K a d * (shapeL t θ K x).v a)) := by
      simp only [mulC]; rw [cross_t, wr]; grind
    rw [rhs, t4i]
    show (if K d then (mulC (fun a b => θ a b * t) x x).v d - fsum (fun y => offK K y * (θ d y * (mulC (fun a b => θ a b * t) x x).v y)) else -((mulC (fun a b => θ a b * t) x x).v d)) = _
    by_cases h : d = o
    · rw [h, Ko, co', wo, SA, sv, co]; simp only [ite_true]; grind
    · rw [w d h, Kn d h, cd' d h, sv, cd d h]; simp; grind

/-- … and its real parts: 0 on K, 2/t off K. -/
theorem shapeL_re (t : α) (θ : Fin n → Fin n → α) (K : Fin n → Bool) (a : Fin n) : (shapeL t θ K (eU a)).r = if K a then 0 else 2 * t⁻¹ := by
  show (eU a : A α n).r + 2 * t⁻¹ * fsum (fun y => offK K y * (eU a : A α n).v y) = _
  rw [fsum_single _ a (fun i hi => by simp only [eU, dlS, ite_eq_right hi]; grind)]
  cases h : K a
  · rw [offK_f h]; simp [eU, dlS]; try grind
  · rw [offK_t h]; simp [eU]; try grind
end zeros
end AN

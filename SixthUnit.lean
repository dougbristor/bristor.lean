-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The sixth unit: a sign rule whose square has more symmetry than its product (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after NoMirror.lean. For the ranked rule a linear onto map that keeps squares keeps products (Theorem A, SquareSym.lean). Not so for every sign
rule. Take rank 5 with every sign +:   e_a² = −1,  e_a e_b = e_b  (a ≠ b).

  * `sixth_square`     g = 2 − (e₁ + e₂ + e₃ + e₄ + e₅) has g² = −1, like a unit
  * `swap_squares`     the linear map that swaps e₅ and g and fixes 1, e₁, …, e₄ keeps every square, over any commutative ring;  `swap_swap`: twice is 1
  * `swap_not_mul`     it does not keep products (1 ≠ 0)
-/

namespace AN
section
variable {α : Type} [Lean.Grind.CommRing α]

/-- Rank 5, every sign +. -/
def plus5 (x y : A α 5) : A α 5 := mulC (fun _ _ => 1) x y

/-- g = 2 − (e₁ + … + e₅). -/
def g6 : A α 5 := ⟨2, fun _ => -1⟩

/-- Swap e₅ and g, fix 1 and e₁ … e₄. -/
def swap6 (x : A α 5) : A α 5 := ⟨x.r + 2 * x.v 4, fun m => if m = 4 then -(x.v 4) else x.v m - x.v 4⟩

theorem plus5_r (x y : A α 5) : (plus5 x y).r = x.r * y.r - (x.v 0 * y.v 0 + x.v 1 * y.v 1 + x.v 2 * y.v 2 + x.v 3 * y.v 3 + x.v 4 * y.v 4) := by
  have s5 : fsum (fun a => x.v a * y.v a) = x.v 0 * y.v 0 + (x.v 1 * y.v 1 + (x.v 2 * y.v 2 + (x.v 3 * y.v 3 + (x.v 4 * y.v 4 + 0)))) := by
    rw [fsum_head, fsum_head, fsum_head, fsum_head, fsum_head]; rfl
  simp only [plus5, mulC]; rw [s5]; grind

theorem plus5_v (x y : A α 5) (m : Fin 5) : (plus5 x y).v m =
    x.r * y.v m + x.v m * y.r + y.v m * (x.v 0 + x.v 1 + x.v 2 + x.v 3 + x.v 4 - x.v m) := by
  have key : cross (fun _ _ => 1) x m = x.v 0 + x.v 1 + x.v 2 + x.v 3 + x.v 4 - x.v m := by
    have e : (fun a : Fin 5 => (if a.val = m.val then (0 : α) else 1) * x.v a) = fun a => x.v a + -1 * (if a = m then x.v a else 0) := by
      funext a
      by_cases h : a = m
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; grind
      · rw [ite_eq_right h, ite_eq_right (fun q => h (Fin.ext q))]; grind
    unfold cross; rw [e, fsum_add, fsum_mul, fsum_single (fun a => if a = m then x.v a else 0) m (by intro i hi; exact ite_eq_right hi)]
    simp only [ite_true]
    have s5 : fsum x.v = x.v 0 + (x.v 1 + (x.v 2 + (x.v 3 + (x.v 4 + 0)))) := by
      rw [fsum_head, fsum_head, fsum_head, fsum_head, fsum_head]; rfl
    rw [show fsum (fun a => x.v a) = fsum x.v from rfl, s5]; grind
  simp only [plus5, mulC]; rw [key]

theorem sixth_square : plus5 (g6 : A α 5) g6 = ⟨-1, fun _ => 0⟩ := by
  apply A.ext'
  · rw [plus5_r]; simp only [g6]; grind
  · intro m; rw [plus5_v]; simp only [g6]; grind

/-- **The swap keeps every square.** -/
theorem swap_squares (x : A α 5) : swap6 (plus5 x x) = plus5 (swap6 x) (swap6 x) := by
  apply A.ext'
  · rw [plus5_r]; simp only [swap6, plus5_r, plus5_v]
    simp only [show ((0 : Fin 5) = 4) = False by decide, show ((1 : Fin 5) = 4) = False by decide, show ((2 : Fin 5) = 4) = False by decide,
      show ((3 : Fin 5) = 4) = False by decide, ite_true, ite_false]; grind
  · intro m; rw [plus5_v]; simp only [swap6, plus5_r, plus5_v]
    simp only [show ((0 : Fin 5) = 4) = False by decide, show ((1 : Fin 5) = 4) = False by decide, show ((2 : Fin 5) = 4) = False by decide,
      show ((3 : Fin 5) = 4) = False by decide, ite_true, ite_false]
    by_cases h : m = 4
    · subst h; simp only [ite_true]; grind
    · simp only [h, ite_false]; grind

theorem swap_swap (x : A α 5) : swap6 (swap6 x) = x := by
  apply A.ext'
  · simp only [swap6, ite_true]; grind
  · intro m; simp only [swap6, ite_true]; split
    · subst_vars; grind
    · grind

/-- **But not every product:** e₅e₁ = e₁ has real part 0, and g·e₁ has real part 1. -/
theorem swap_not_mul (h1 : (1 : α) ≠ 0) : swap6 (plus5 (eU 4) (eU 0) : A α 5) ≠ plus5 (swap6 (eU 4)) (swap6 (eU 0)) := by
  intro h
  have hr := congrArg A.r h
  have l : (swap6 (plus5 (eU 4) (eU 0) : A α 5)).r = 0 := by
    simp only [swap6, plus5_r, plus5_v, eU, dlS]; simp; grind
  have r : (plus5 (swap6 (eU 4)) (swap6 (eU 0)) : A α 5).r = 1 := by
    rw [plus5_r]; simp only [swap6, eU, dlS]; simp; grind
  rw [l, r] at hr; exact h1 hr.symm
end
end AN

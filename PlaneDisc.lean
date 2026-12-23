-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The planes are complex: λ² − 4k < 0 (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-22 by insights, an AI agent.
The ranked rule only (not any signs). Goes after PlaneCount.lean, which has u_S² = −k + λu_S (`uS_sq`) but no order on the field.

  * `disc_neg`           λ² − 4k < 0 for every non-empty S, over any ordered field: no plane is dual or split
  * `root_of_minus_one`  with square roots (ℝ), span{1, u_S} holds a square root of −1, so it is a copy of ℂ
-/

namespace BN
section disc
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
open Lean.Grind

theorem par_01 (S : List Bool) : (par S : α) = 0 ∨ (par S : α) = 1 := by
  rw [par_eq]; split
  · exact Or.inr rfl
  · exact Or.inl rfl
theorem cnt_nonneg (S : List Bool) : (0 : α) ≤ cnt S := by
  induction S with
  | nil => simp only [cnt]; grind
  | cons s S ih => have := OrderedRing.zero_lt_one (R := α); cases s <;> simp only [cnt] <;> grind
theorem cnt_pos (S : List Bool) (hS : S.any id = true) : (1 : α) ≤ cnt S := by
  induction S with
  | nil => simp at hS
  | cons s S ih =>
    cases s
    · simp only [cnt]; exact ih (by simpa using hS)
    · have := cnt_nonneg (α := α) S; simp only [cnt]; grind

/-- **The discriminant is negative.** u_S² = −k + λu_S (`uS_sq`) with λ² − 4k < 0, so no plane is dual or split. -/
theorem disc_neg (S : List Bool) (hS : S.any id = true) : (1 - par S) * (1 - par S) - 4 * cnt S < (0 : α) := by
  have h := cnt_pos (α := α) S hS
  have := OrderedRing.zero_lt_one (R := α)
  rcases par_01 (α := α) S with e | e <;> rw [e] <;> grind

/-- **Each plane is a copy of ℂ:** with square roots available, span{1, u_S} holds an element p + q·u_S (q ≠ 0) whose square is −1. -/
theorem root_of_minus_one (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (S : List Bool) (hS : S.any id = true) :
    ∃ p q : α, q ≠ 0 ∧ mulV p p (smulL q (uS S)) (smulL q (uS S)) = (-1, zeros S.length) := by
  have hd := disc_neg (α := α) S hS
  have h := uS_sq (α := α) S
  rw [sq_closed] at h
  have hq0 := (Prod.mk.inj h).2
  generalize hl : (1 : α) - par S = l at hd hq0
  obtain ⟨c, c0, hc⟩ := hsqrt (4 * cnt S - l * l) (by grind)
  have cne : c ≠ 0 := by intro e; rw [e] at hc; grind
  have ci : c * c⁻¹ = 1 := by grind
  refine ⟨-l * c⁻¹, 2 * c⁻¹, ?_, ?_⟩
  · intro e
    have : (2 : α) = 2 * c⁻¹ * c := by grind
    rw [e] at this; grind
  · rw [sq_closed]
    refine Prod.ext ?_ ?_
    · have hs : sumsq (uS S : List α) = cnt S := sumsq_altVec false S
      simp only [sumsq_smulL, hs]
      have : -l * c⁻¹ * (-l * c⁻¹) - 2 * c⁻¹ * (2 * c⁻¹) * cnt S = -(c * c * (c⁻¹ * c⁻¹)) := by rw [hc]; grind
      rw [this]; grind
    · simp only
      rw [qv_split]
      have h4 := qv_smulL (2 * c⁻¹) 0 (uS S)
      rw [show 2 * c⁻¹ * (0 : α) = 0 by grind, hq0, smulL_smulL] at h4
      rw [h4, smulL_smulL, addL_smulL, show 2 * c⁻¹ * (2 * c⁻¹) * l + (-l * c⁻¹ + -l * c⁻¹) * (2 * c⁻¹) = (0 : α) by grind, smulL_zero]
      congr 1; exact length_altVec false S

end disc
end BN

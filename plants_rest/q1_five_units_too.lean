-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): up to FIVE units, a map that keeps squares keeps products (false: SixthUnit.lean, five units). It is the proof of `below_five` with 5 for 4; only the last
-- step can break, where four zeros and one more unit fit into five. True twin first: the same proof's lemma holds up to four.
namespace AN
section q1
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {s s' : Fin n → Fin n → α} {L : A α n → A α n}
open Lean.Grind
example (hn : n ≤ 4) (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) (H : SqMap s s' L) (x y : A α n) : L (mulC s x y) = mulC s' (L x) (L y) := below_five hn hs hs' H x y -- twin
theorem q1_below_six (hn : n ≤ 5) (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) (H : SqMap s s' L) (x y : A α n) :
    L (mulC s x y) = mulC s' (L x) (L y) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  revert x y; apply Classical.byContradiction; intro no
  obtain ⟨f, b, hb⟩ := (loses_product_iff hs hs' H).mp no
  -- four ones and one more number make at least five units
  have i1 : ∀ i : Fin n, ind (L (eU i)).r ≤ 1 := fun i => by rcases ind01 (L (eU i)).r with j | j <;> rw [j] <;> grind
  have := fsum_mono (f := fun i => ind (L (eU i)).r + (if i = b then 1 else 0)) (g := fun _ => 1) (fun i => by
    by_cases h : i = b
    · rw [h, ind_n hb]; simp; try grind
    · have := i1 i; rw [ite_eq_right h]; grind)
  rw [fsum_add, f, fsum_single _ b (fun i hi => ite_eq_right hi)] at this; simp only [ite_true] at this
  have four : fsum (fun _ : Fin n => (1 : α)) ≤ 5 := by
    clear this i1 hb b f no H hs hs'
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with h | h | h | h | h | h <;> subst h <;> simp only [fsum] <;> grind
  grind
end q1
end AN

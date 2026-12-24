-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_o_sorry {n : Nat} (hn : 5 ≤ n) : ∃ (s : Fin n → Fin n → Rat) (L : AN.A Rat n → AN.A Rat n), AN.SqMap s s L ∧ ¬ ∀ x y, L (AN.mulC s x y) = AN.mulC s (L x) (L y) := by sorry

-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_u_sorry {n : Nat} (t t' : Rat) (two : ∃ a b : Fin n, a ≠ b) (s s' : Fin n → Fin n → Rat) (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = t' * t')
    (L : AN.A Rat n → AN.A Rat n) (H : AN.SqMap s s' L) : t * t = t' * t' := by sorry

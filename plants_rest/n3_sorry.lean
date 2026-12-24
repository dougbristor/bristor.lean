-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_n_sorry {n : Nat} (s s' : Fin n → Fin n → Rat) (L : AN.A Rat n → AN.A Rat n) (H : AN.SqMap s s' L) (a₁ a₂ b₀ : Fin n) (h : a₁ ≠ a₂) (z1 : (L (AN.eU a₁)).r = 0)
    (z2 : (L (AN.eU a₂)).r = 0) (nb : (L (AN.eU b₀)).r ≠ 0) : AN.fsum (fun a => AN.ind (L (AN.eU a)).r) = 4 := by sorry

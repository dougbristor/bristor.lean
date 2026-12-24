-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_r_sorry {n : Nat} (t : Rat) (ht : t ≠ 0) (s s' : Fin n → Fin n → Rat) (L : AN.A Rat n → AN.A Rat n) (H : AN.SqMap s s' L) :
    (∀ a, (L (AN.eU a)).r = 0) ∨ AN.fsum (fun a => AN.ind (L (AN.eU a)).r) * (t * t) = 4 := by sorry

-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): five units K in place of four (false: at rank 6, 2 − (e₁ + … + e₅) − e₆ has real part of the square −2, not −1). True twins first: four units, and that −2.
noncomputable def o2K (k : Nat) (a : Fin 6) : Bool := decide (a.val < k)
example : (AN.mulC (fun _ _ => (1 : Rat)) (AN.famL (o2K 4) AN.turn4 (AN.eU 5)) (AN.famL (o2K 4) AN.turn4 (AN.eU 5))).r = -1 := by decide +kernel -- twin
example : (AN.mulC (fun _ _ => (1 : Rat)) (AN.famL (o2K 5) id (AN.eU 5)) (AN.famL (o2K 5) id (AN.eU 5))).r = -2 := by decide +kernel -- twin
example : (AN.mulC (fun _ _ => (1 : Rat)) (AN.famL (o2K 5) id (AN.eU 5)) (AN.famL (o2K 5) id (AN.eU 5))).r = -1 := by decide +kernel

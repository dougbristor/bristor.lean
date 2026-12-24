-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the plane of e₁ − e₂ is complex at every t (false: at t = 3 its discriminant is 9 − 8). True twins first: t = 2, and k = 3 at t = 100.
example : (AN.uE (fun _ : Fin 3 => true) : AN.A Rat 3).v 0 = 1 ∧ (AN.uE (fun _ : Fin 3 => true) : AN.A Rat 3).v 1 = -1 ∧ (AN.uE (fun _ : Fin 3 => true) : AN.A Rat 3).v 2 = 1 := by decide +kernel -- twin
example : AN.discT (2 : Rat) (fun _ : Fin 2 => true) = -4 ∧ AN.discT (2 : Rat) (fun _ : Fin 2 => true) < 0 := by decide +kernel -- twin
example : AN.discT (100 : Rat) (fun _ : Fin 3 => true) < 0 := by decide +kernel -- twin
example : ¬ (AN.discT (3 : Rat) (fun _ : Fin 2 => true) < 0) := by decide +kernel -- twin
example : AN.discT (3 : Rat) (fun _ : Fin 2 => true) < 0 := by decide +kernel

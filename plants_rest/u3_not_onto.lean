-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the map need not be onto (false: 0 is linear and keeps squares between any two dials). True twin first: 0 keeps squares from t = 1 to t = 2.
example : ∀ x : AN.A Rat 2, AN.smul 0 (AN.mulC (fun _ _ => 1) x x) = AN.mulC (fun _ _ => 2) (AN.smul 0 x) (AN.smul 0 x) := fun x => AN.A.ext' (by simp [AN.smul, AN.mulC, AN.fsum]; try grind) (fun m => by simp [AN.smul, AN.mulC]; try grind) -- twin
example : ∃ x : AN.A Rat 2, (AN.smul 0 x).r = 1 := ⟨AN.one, by simp [AN.smul, AN.one]⟩

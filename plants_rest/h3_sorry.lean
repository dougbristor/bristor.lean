-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): a sorry on the theorem's shape.
theorem plant_h_sorry {n : Nat} (hn : 3 ≤ n) (v : AN.A Rat n) (hv : v ≠ ⟨0, fun _ => 0⟩) :
    ¬ (AN.Thin (fun x => AN.mul x v) ∧ AN.Thin (fun x => AN.mul v x)) := by sorry

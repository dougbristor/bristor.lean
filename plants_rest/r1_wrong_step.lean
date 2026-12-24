-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the swap of the last unit with 2/t − Σe keeps squares at a wrong step (three units at t = 2: false, there p t² = 8). True twins first: at p t² = 4 it does (two units at
-- t = 2, ten units at t = 2/3), and the two sides at the wrong step are these numbers.
example : AN.SqMap (fun _ _ => (2 : Rat)) (fun _ _ => 2) (AN.swapT (n := 1) (2 : Rat)) := (AN.dial_taken (by decide +kernel) (by decide +kernel)).1 -- twin
example : AN.SqMap (fun _ _ => (2/3 : Rat)) (fun _ _ => 2/3) (AN.swapT (n := 9) (2/3 : Rat)) := (AN.dial_taken (by decide +kernel) (by decide +kernel)).1 -- twin
example : (AN.swapT 2 (AN.mulC (fun _ _ => 2) (AN.eU 2) (AN.eU 2)) : AN.A Rat 3).r = -1 ∧ (AN.mulC (fun _ _ => (2 : Rat)) (AN.swapT (n := 2) 2 (AN.eU 2)) (AN.swapT 2 (AN.eU 2))).r = -2 := by decide +kernel -- twin
example : (AN.swapT 2 (AN.mulC (fun _ _ => 2) (AN.eU 2) (AN.eU 2)) : AN.A Rat 3).r = (AN.mulC (fun _ _ => (2 : Rat)) (AN.swapT (n := 2) 2 (AN.eU 2)) (AN.swapT 2 (AN.eU 2))).r := by decide +kernel

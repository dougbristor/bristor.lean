-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): i − j closes for every choice of signs (false for all signs +: there i + j closes instead; true twin first).
def g1 (c : Fin 2 → Int) (m : Fin 2) : Int := AN.fsum (fun a : Fin 2 => (if a.val = m.val then 0 else AN.sb true) * c a)
example : g1 (fun _ => 1) 0 = g1 (fun _ => 1) 1 := by decide -- twin
example : g1 (fun m => if m = 0 then 1 else -1) 0 = g1 (fun m => if m = 0 then 1 else -1) 1 := by decide

-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): σ is an anti-automorphism (it is an automorphism; that is what makes Theorem B work). e₁e₂ at rank 2.
example : (AN.sigma (AN.mul (AN.A.mk 0 (fun m => if m = 0 then 1 else 0)) (AN.A.mk 0 (fun m => if m = 0 then 0 else 1)) : AN.A Int 2)).v 0
    = (AN.mul (AN.sigma (AN.A.mk 0 (fun m => if m = 0 then 0 else 1))) (AN.sigma (AN.A.mk 0 (fun m => if m = 0 then 1 else 0))) : AN.A Int 2).v 0 := by decide

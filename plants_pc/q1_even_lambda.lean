-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): even k with lambda = 0 (the odd-k formula), k = 2. True value: u_S^2 = -2 + u_S.
example : BN.mulV (0 : Int) 0 (BN.uS [true, true]) (BN.uS [true, true]) = (-2, BN.smulL 0 (BN.uS [true, true])) := by
  decide

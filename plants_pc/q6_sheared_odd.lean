-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the sheared-root identity claimed for ODD k (k = 3), where u_S^2 = -3 and (2u-1)^2 = -11 - 4u, not -11.
example : BN.mulV (-1 : Int) (-1) (BN.smulL 2 (BN.uS [true, true, true])) (BN.smulL 2 (BN.uS [true, true, true])) =
    (1 - 4 * 3, BN.smulL 0 (BN.uS [true, true, true])) := by decide

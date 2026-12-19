-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the legacy j-roll sign at general rank, e_1 e_2 = -e_2 (canon: +e_2).
example : BN.mulV (0 : Int) 0 (BN.unitL 4 0) (BN.unitL 4 1) = (0, BN.smulL (-1) (BN.unitL 4 1)) := by decide

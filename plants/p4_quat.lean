-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): Hamilton's i·j = k
theorem plant_quat : B3.mul (B3.e 1) (B3.e 2) = B3.e 3 := by decide

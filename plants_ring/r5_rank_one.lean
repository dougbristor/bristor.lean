-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the 2(n+1) maps are pairwise different at rank 1 too (false: on 2 points, m + k = k − m).
example : ∃ m : Fin (1 + 1), AN.cyc false 0 m ≠ AN.cyc true 0 m := by decide

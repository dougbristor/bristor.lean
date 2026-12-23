-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): only 1 and σ keep squares at every t ≠ 0 (false at t² = 4: the hypothesis t² ≠ 4 cannot be dropped).
theorem plant_no_four {α : Type} [Lean.Grind.Field α] {n : Nat} (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0)
    {L : AN.A α n → AN.A α n} (H : AN.SquareSymT t L) : (∀ x, L x = x) ∨ (∀ x, L x = AN.sigma x) :=
  AN.two_only hn h2 ht (by intro h; grind) H

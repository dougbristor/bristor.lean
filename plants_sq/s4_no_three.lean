-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the light edge differs from the others WITHOUT 3 ≠ 0 (false over F₃, where ¼ = 1).
theorem plant_no_three {α : Type} [Lean.Grind.Field α] (h2 : (2 : α) ≠ 0) : (AN.hf * AN.hf : α) ≠ 1 := by
  have hh := AN.hf_eq h2
  intro h; grind

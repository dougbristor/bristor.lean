-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the same theorem for signs that are not antisymmetric (false: SixthUnit.lean, rank 5, every sign +). True twin first: a 3-cycle.
noncomputable def m2c : Fin 3 → Fin 3 → Rat := fun a b => if (a.val + 1) % 3 = b.val then 1 else -1
example (L : AN.A Rat 3 → AN.A Rat 3) (H : AN.SqSym m2c L) := AN.squares_give_products (s := m2c) (τ := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) H -- twin
example (L : AN.A Rat 5 → AN.A Rat 5) (H : AN.SqSym (fun _ _ => (1 : Rat)) L) := AN.squares_give_products (s := fun _ _ => (1 : Rat)) (τ := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) H

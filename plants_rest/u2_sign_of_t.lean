-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
-- PLANT (must fail): the square knows t itself, not only t² (false: turning every sign is t to −t). True twin first: t = 1 and t' = −1 with the same rule.
example : AN.SqMap (n := 2) (fun _ _ => (1 : Rat)) (fun _ _ => 1) (fun x => x) ∧ (1 : Rat) * 1 = 1 * 1 ∧ (1 : Rat) * 1 = -1 * -1 := ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun y => ⟨y, rfl⟩, fun _ => rfl⟩, by decide +kernel, by decide +kernel⟩ -- twin
example (t t' : Rat) (hs : ∀ a b : Fin 2, a ≠ b → (1 : Rat) * 1 = t * t) (hs' : ∀ a b : Fin 2, a ≠ b → (1 : Rat) * 1 = t' * t') (L : AN.A Rat 2 → AN.A Rat 2) (H : AN.SqMap (fun _ _ => 1) (fun _ _ => 1) L) : t = t' := by
  have := AN.one_dial ⟨0, 1, by decide⟩ hs hs' H
  grind

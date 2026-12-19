-- PLANT (must fail): a sorry on the main theorem's shape (Lean only warns; check.sh must refuse it).
theorem plant_pc_sorry {α : Type} [Lean.Grind.CommRing α] (r : α) (v : List α) :
    BN.closedPlane r v ↔ ∃ (κ : α) (S : List Bool), v = BN.smulL κ (BN.uS S) := by sorry

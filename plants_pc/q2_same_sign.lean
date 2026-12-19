-- PLANT (must fail): the non-alternating direction i + j closes (it does not: (i+j)^2 has vector part -i + j).
example : ∃ b : Int, BN.qv 0 0 [1, 1] = BN.smulL b [(1 : Int), 1] := ⟨-1, by decide⟩

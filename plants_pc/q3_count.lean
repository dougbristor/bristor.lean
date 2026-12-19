-- PLANT (must fail): 2^n planes instead of 2^n - 1 (counting the empty subset), n = 3.
example : ((BN.subsets 3).filter (fun S => S.any id)).length = 8 := by decide

import ManyamaQuadratic

open Finset ArithmeticFunction
open scoped Moebius

example : (∑ j ∈ Icc 1 2, ∑ k ∈ Icc 1 3, μ (j * k)) = -1 := by decide +kernel
example : manyamaSum 4 = -1 ∧ manyamaSum 5 = 1 := by decide +kernel

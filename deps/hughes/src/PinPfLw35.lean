import Cof2Pins

/-! Kernel proof of the frozen pin `Cof2Pins.Lw35` (node n40): `Cof2.Lw 3 5 = 3`.
`cZ 3` is the product over the primes `{2, 3}` of `Icc 1 3` of `p / (p - 1)` (real division), that is
`2 * (3/2) = 3`; `Nat.primeFactors 5 = {5}` and `3 < 5`, so `RZ 3 5 = 1`. -/

namespace PinPfLw35

open Finset

theorem lw35 : Cof2Pins.Lw35 := by
  have hf : ⌊(3 : ℝ)⌋₊ = 3 := by simp
  have hs : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
  have hp : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors (by norm_num)
  unfold Cof2Pins.Lw35 Cof2.Lw Rough.cZ ArcsMS.RZ
  rw [hf, hs, hp]
  norm_num

end PinPfLw35

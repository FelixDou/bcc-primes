import Cof2Pins

/-! Kernel proof of the frozen pin `Cof2Pins.Lw21` (node n36): `Cof2.Lw 2 1 = 2`.
`cZ 2` is the product over the primes of `Icc 1 ⌊2⌋₊ = Icc 1 2`, that is over `{2}`, of `p / (p - 1)`, so `2`;
`RZ 2 1 = 1` because `Nat.primeFactors 1 = ∅`. -/

namespace PinPfLw21

open Finset

theorem lw21 : Cof2Pins.Lw21 := by
  have hf : ⌊(2 : ℝ)⌋₊ = 2 := by simp
  have hs : (Icc 1 2).filter Nat.Prime = {2} := by decide
  unfold Cof2Pins.Lw21 Cof2.Lw Rough.cZ ArcsMS.RZ
  rw [hf, hs]
  norm_num

end PinPfLw21

import Cof2Pins

/-! Kernel proof of the frozen pin `Cof2Pins.Lw36` (node n45): `Cof2.Lw 3 6 = 0`.
`2 ∈ Nat.primeFactors 6` and `3 < 2` fails, so `RZ 3 6 = 0`, and `Lw 3 6 = cZ 3 * 0 = 0`. -/

namespace PinPfLw36

theorem lw36 : Cof2Pins.Lw36 := by
  unfold Cof2Pins.Lw36 Cof2.Lw ArcsMS.RZ
  have h2 : (2 : ℕ) ∈ Nat.primeFactors 6 :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, by norm_num, by norm_num⟩
  rw [ite_eq_right]
  · simp
  · intro h
    have := h 2 h2
    norm_num at this

end PinPfLw36

import ThmCofPlan

namespace CofBands1162

open Dirty EngineEnd Finset

theorem startToBands : ThmCofPlan.StartToBands := by
  intro X c θ x w1 Cflat h8c hw1 hCw hSB
  obtain ⟨hB1, ⟨t, ht, htw⟩, hB4⟩ := hSB
  refine ⟨hB1, ?_, ?_, hB4⟩
  · intro i j hij
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have htij : t i + 1 ≤ t j := ht hlt
    rw [htw i, htw j]
    calc 8 * c * (w1 * (8 * c) ^ t i) = w1 * (8 * c) ^ (t i + 1) := by ring
      _ ≤ w1 * (8 * c) ^ t j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h8c htij) hw1
  · intro i
    rw [htw i]
    calc Cflat * Real.log (Real.log x) ≤ w1 := hCw
      _ = w1 * 1 := (mul_one w1).symm
      _ ≤ w1 * (8 * c) ^ t i := mul_le_mul_of_nonneg_left (one_le_pow₀ h8c) hw1

end CofBands1162

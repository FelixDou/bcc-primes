import MertensCorrectionDefs

namespace MertensV3

theorem correctionPins_of (hcore : CorePins) : CorrectionPins := by
  refine ⟨hcore, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [primeCorrection]
  · simp [primeCorrection]
  · have h : Nat.primesLE 2 = {2} := by decide
    norm_num [primeCorrection, h]
  · have h : Nat.primesLE 4 = {2, 3} := by decide
    norm_num [primeCorrection, h]
  · intro n p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    exact mul_pos (by linarith) (by linarith)

end MertensV3

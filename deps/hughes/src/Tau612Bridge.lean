import HeadPlan602
import Tau2Stmt

namespace Tau612Bridge

/-- The real-cutoff input specializes to the frozen natural-cutoff target;
the empty cutoff T=0 is proved directly. -/
theorem from_real (h : Tau2Stmt.Tau2) : EngineHeadPlan.Tau2 := by
  intro T
  by_cases hT : T = 0
  · subst T
    simp
  · have hT1 : (1 : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hT
    simpa using h (T : ℝ) hT1

/-- Conversely, the frozen natural form suffices for every source cutoff U≥1.
This records why the statement of n30 is sufficient at source lines 894 and 947. -/
theorem real_of_nat (h : EngineHeadPlan.Tau2) : Tau2Stmt.Tau2 := by
  intro U hU
  have hF : 1 ≤ ⌊U⌋₊ := (Nat.one_le_floor_iff U).mpr hU
  have hFr : (1 : ℝ) ≤ (⌊U⌋₊ : ℝ) := by exact_mod_cast hF
  have hFU : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hlog : Real.log (⌊U⌋₊ : ℝ) ≤ Real.log U :=
    Real.log_le_log (by linarith) hFU
  have hlog0 : 0 ≤ Real.log (⌊U⌋₊ : ℝ) := Real.log_nonneg hFr
  calc
    (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ((Nat.divisors n).card : ℝ) ^ 2)
        ≤ (⌊U⌋₊ : ℝ) * (1 + Real.log (⌊U⌋₊ : ℝ)) ^ 3 := h ⌊U⌋₊
    _ ≤ U * (1 + Real.log U) ^ 3 := by gcongr

end Tau612Bridge

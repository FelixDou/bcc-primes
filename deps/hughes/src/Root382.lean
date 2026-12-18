import MertensV3
import MertensV3TransferDefs

namespace MertensV3

theorem root382 (hfirst : First) (htransfer : PartialSummation) : V3 := by
  refine ⟨htransfer.1, hfirst.1, ?_⟩
  intro c hc eps heps
  obtain ⟨C, hC, hbound⟩ := htransfer.2.2 hfirst
  refine ⟨max (Real.log 2) (C / eps), ?_⟩
  intro w hw
  have hwlog : Real.log 2 ≤ w := (le_max_left _ _).trans hw
  have hwpos : 0 < w := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hwlog
  have hquot : C / eps ≤ w := (le_max_right _ _).trans hw
  have hCw : C ≤ eps * w := by
    have h := (div_le_iff₀ heps).mp hquot
    nlinarith
  exact (hbound c (le_of_lt hc) w hwlog).trans ((div_le_iff₀ hwpos).mpr hCw)

end MertensV3

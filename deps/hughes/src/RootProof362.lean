import MainM2
import MainM2Eps
import MainM2Bound
import MainM2Power

namespace M2Proof362

theorem root (heps : MainM2.Eps) (hbound : MainM2.Bound) (hpower : MainM2.Power) :
    MainM2.M2 := by
  refine ⟨heps.1, ?_⟩
  intro K A0 C theta cY ctheta Cl Cd hK hA0 hC ht ht1 hcY hct hCl hCd
  refine ⟨Cl * (Real.log 2 + ctheta + 40 * cY ^ (1 / 20 : ℝ) + 2)
      + Cd * (Real.sqrt (K : ℝ) + Real.sqrt ((K : ℝ) ^ K)
          + (K : ℝ) ^ K * (1 + cY ^ (1 / 20 : ℝ))),
    max 1 (((K : ℝ) ^ K) ^ 4), ?_⟩
  intro L f Y J R hL0 hR hRL hq hf hY hfc hlog
  have hL : 1 ≤ L := le_trans (le_max_left _ _) hL0
  have hKL : ((K : ℝ) ^ K) ^ 4 ≤ L := le_trans (le_max_right _ _) hL0
  have hf1 : 1 ≤ f := (Real.one_le_rpow hL (by positivity : (0 : ℝ) ≤ 4 * C * K + 1)).trans hf
  refine ⟨heps.2 K C hK hC L f J R hL hKL hRL hq hf, ?_⟩
  intro M hM
  obtain ⟨hP, hPB⟩ := hbound.2 K A0 C theta cY ctheta Cl Cd
    hA0.le hC.le ht.le hcY hct.le hCl hCd L f Y J R hL hf1 hY hRL hfc hlog
  exact (hpower.2 _ R M hP hR hM).trans hPB

end M2Proof362

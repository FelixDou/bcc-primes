import EngAsmPlan
import PartUnity851

/-! Adapter for n39, the paper line 881.
The original feasibility module is retained under its original module name.
The frozen interface additionally asks for eta's compact support and nonnegativity.
-/

namespace EngineAsm.Gate863

theorem eta_nonneg (t : ℝ) : 0 ≤ PartUnity851.eta t := by
  by_cases ht : t < 1
  · rw [PartUnity851.eta_support t (Or.inl ht)]
  · have ht1 : 1 ≤ t := le_of_not_gt ht
    have hm := Real.smoothTransition.monotone
      (show t / 2 - 1 ≤ t - 1 by linarith)
    exact sub_nonneg.mpr hm

theorem eta_compact : HasCompactSupport PartUnity851.eta := by
  refine HasCompactSupport.intro (K := Set.Icc (1 : ℝ) 4) isCompact_Icc ?_
  intro t ht
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  exact PartUnity851.eta_support t ht

theorem partUnity : EngineAsm.Plan.PartUnity :=
  ⟨PartUnity851.eta, PartUnity851.psi, 1, 1, 5,
    one_pos, one_pos, by norm_num,
    PartUnity851.eta_smooth, eta_compact, PartUnity851.eta_support,
    fun t => ⟨eta_nonneg t, PartUnity851.eta_bound t⟩,
    PartUnity851.partition, PartUnity851.psi_smooth, PartUnity851.psi_compact,
    PartUnity851.psi_bound, PartUnity851.psi_support, PartUnity851.psi_one⟩

end EngineAsm.Gate863

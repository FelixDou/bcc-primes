import MsChain

/-!
# unit: the roots Mstt (n7) and MuKF (n10) from their frozen pieces

Proofs of the two roots only, by modus ponens from the frozen statements; no piece is proved here.
The bodies are those of `Roots731.lean` (attached to n7, reviewed in unit), under a fresh namespace,
importing only the frozen `MsChain` (hence `MsCore`, `MsPlan`, `MsTargets`, `MsDefs`).

* `mstt_root`: frozen `Mstt` (n7) from `InvL` (n26), `SmallT` (n72), `CoreMC` (n68), `PartSumHalf` (n70),
 `MsttAssembly` (n74).
* `muKF_root`: frozen `MuKF` (n10) from `InvL` (n26), `BoxZeta` (n81), `MuCore` (n79), `MuAssembly` (n77),
 through `invL_unpack` (frozen `InvL` gives `InvLAt` with the same `δ`) and `invLAt_pos` (sign normalization).
-/

namespace Roots748

open ArcsMS ArcsMSCore ArcsMSChain Complex

/-- n7 from its five pieces. -/
theorem mstt_root (hI : ArcsMSPlan.InvL) (hS : SmallT) (hC : CoreMC) (hP : PartSumHalf)
    (hA : MsttAssembly) : Mstt :=
  hA hI hS hC hP

/-- Frozen `InvL` (n26) gives the package `InvLAt` with the same `δ`. -/
theorem invL_unpack (hI : ArcsMSPlan.InvL) (hK : KhaleZF) (hF : FordHurwitz) (A : ℝ) (hA : 0 < A) :
    ∃ C1 C X0 : ℝ, InvLAt A C1 C X0 := by
  obtain ⟨C1, C, X0, H⟩ := hI hK hF A hA
  refine ⟨C1, C, X0, ?_⟩
  intro X hX q hq0 χ hq σ τ h1 h2 h3
  exact H X hX q χ hq (dlt q X) rfl σ τ h1 h2 h3

/-- Sign normalization: `C1 ≥ 0`, `C ≥ 1`, `X ≥ 3` (so `log X ≥ 1`). -/
theorem invLAt_pos {A C1 C X0 : ℝ} (H : InvLAt A C1 C X0) :
    InvLAt A (max C1 0) (max C 1) (max X0 3) := by
  intro X hX q hq0 χ hq σ τ h1 h2 h3
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hne, hb⟩ := H X hX0 q χ hq σ τ h1 h2 h3
  refine ⟨hne, le_trans hb ?_⟩
  have hL1 : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ X := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he
  have hpow : Real.log X ^ C1 ≤ Real.log X ^ (max C1 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hpos : 0 < Real.log X ^ C1 := Real.rpow_pos_of_pos (by linarith) _
  have hpos' : 0 < Real.log X ^ (max C1 0) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_or_gt 0 C with hC | hC
  · calc C * Real.log X ^ C1 ≤ C * Real.log X ^ (max C1 0) := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ max C 1 * Real.log X ^ (max C1 0) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos'.le
  · have hneg : C * Real.log X ^ C1 < 0 := mul_neg_of_neg_of_pos hC hpos
    have hnn : 0 ≤ max C 1 * Real.log X ^ (max C1 0) :=
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hpos'.le
    linarith

/-- n10 from its four pieces. -/
theorem muKF_root (hI : ArcsMSPlan.InvL) (hB : BoxZeta) (hC : MuCore) (hM : MuAssembly) : MuKF := by
  intro hK hF A hA
  obtain ⟨C1, C, X0, H⟩ := invL_unpack hI hK hF A hA
  obtain ⟨K, X1, hb⟩ := hC A (max C1 0) (max C 1) (max X0 3) hA (le_max_right _ _)
    (le_trans zero_le_one (le_max_right _ _)) (invLAt_pos H) hB
  exact hM A K X1 hA hb

end Roots748

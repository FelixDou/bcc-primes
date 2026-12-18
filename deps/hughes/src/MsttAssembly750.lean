import MsChain
namespace MsttAssembly750
open ArcsMS ArcsMSCore ArcsMSChain Complex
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


theorem main : MsttAssembly := by
  intro hI hS hC hP hK hF hSW hMu α A hα hα1 hA
  obtain ⟨C1, C, X0, HI⟩ := invL_unpack hI hK hF A hA
  obtain ⟨KC, XC, HC⟩ := hC A α (max C1 0) (max C 1) (max X0 3)
    hA hα hα1 (le_max_right _ _) (le_trans zero_le_one (le_max_right _ _))
    (invLAt_pos HI)
  obtain ⟨KS, XS, HS⟩ := hS hSW hMu A α (2 * A + max C1 0 + 2)
    hA hα hα1 (by positivity)
  let K : ℝ := max (max KC KS) 0
  refine ⟨3 * K, max (max XC XS) (max 3 (Real.exp (Real.log 2 / α))), ?_⟩
  intro X hX q χ hq0 hq t ht a b ha hb
  have hXC : XC ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hXS : XS ≤ X := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX
  have hXe : Real.exp (Real.log 2 / α) ≤ X :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX
  have hXp : 0 < X := by linarith
  have hN : (2 : ℝ) ≤ X ^ α := by
    rw [Real.rpow_def_of_pos hXp]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log X * α) := Real.exp_le_exp.mpr (by
        have hl := Real.log_le_log (Real.exp_pos _) hXe
        rw [Real.log_exp] at hl
        have := (div_le_iff₀ hα).mp hl
        nlinarith)
  have hE : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKC : KC ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKS : KS ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hpref : ∀ u : ℝ, X ^ α / 2 ≤ u → u ≤ 2 * X ^ α →
      ‖pre χ t u‖ ≤ K * u * Real.log X ^ (-A) := by
    intro u hu hu2
    have hu0 : 0 ≤ u := by linarith
    rcases le_or_gt |t| (T1p A (max C1 0) X) with hsmall | hlarge
    · exact (HS X hXS q χ hq0 hq t hsmall u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKS hu0) hE)
    · haveI : NeZero q := ⟨by omega⟩
      exact (HC X hXC q χ hq t hlarge ht u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hu0) hE)
  have H := hP q χ t (X ^ α) K (Real.log X ^ (-A)) hN hK0 hE hpref a b ha hb
  have heq : (X ^ α) ^ (1 / 2 : ℝ) = X ^ (α / 2) := by
    rw [← Real.rpow_mul hXp.le]
    congr 1
    ring
  simpa only [heq, mul_assoc] using H
end MsttAssembly750

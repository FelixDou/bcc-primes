import BCCModel
import PrimesAPJob
import LeanLabBV.PNTPort.PsiChi.SiegelWalfisz
import AuditMertensFinal
import AuditFundLemma
import DyadicPrimesJob

/-!
# Removing the hypotheses from the BCC model estimate
Use Hubbard's GoldbachLean proof of Siegel–Walfisz, as ported by Hughes.
For large modulus the loss of one factor q permits a Chebyshev bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace BCC.Progressions
open Finset LeanLabBV.PNTPort

theorem psi : PrimesAPJob.PsiNP := by
  intro A hA
  obtain ⟨c,K,hc,h⟩ := PsiChi.psiChi_nonprincipal_bound A hA
  obtain ⟨J,hJ,hj⟩ := BV.exp_neg_sqrt_log_le c hc A
  let B := Real.log 4 + 4
  let C := max (|K| * J) B
  refine ⟨C,?_⟩
  intro q χ hq hχ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hB : 0 < B := by unfold B; positivity
  have hBC : B ≤ C := le_max_right _ _
  have hC : 0 < C := hB.trans_le hBC
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have : NeZero q := ⟨by omega⟩
  have hχ1 : χ ≠ 1 := fun he => hχ (he ▸ DirichletCharacter.conductor_one)
  have heq :
      (∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) =
      BV.psiChi x χ := sum_congr rfl fun _ _ => mul_comm _ _
  rw [heq, Real.rpow_neg hl.le, ← div_eq_mul_inv]
  by_cases hd : (q:ℝ) ≤ Real.log x ^ A
  · calc
      _ ≤ K*x*Real.exp (-c*Real.sqrt (Real.log x)) := h x hx q χ hχ1 hd
      _ ≤ |K| * x*Real.exp (-c*Real.sqrt (Real.log x)) := by
        gcongr
        exact le_abs_self _
      _ ≤ |K| * x*(J/Real.log x^A) :=
        mul_le_mul_of_nonneg_left (hj x hx) (by positivity)
      _ = |K| * J*x / Real.log x^A := by ring
      _ ≤ C*q*x / Real.log x^A := by
        have hk : |K| * J ≤ C*q := (le_max_left _ _ : |K| * J ≤ C).trans
          (le_mul_of_one_le_right hC.le hq1)
        gcongr
  · calc
      _ ≤ Chebyshev.psi x := PsiChi.norm_psiChi_le χ x
      _ ≤ B*x := Chebyshev.psi_le_const_mul_self hx0.le
      _ ≤ C*x := mul_le_mul_of_nonneg_right hBC hx0.le
      _ ≤ C*q*x / Real.log x^A := by
        rw [le_div_iff₀ (by positivity), mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_of_not_ge hd) hC.le) hx0.le

theorem ap : Moduli.APIn := PrimesAPJob.apBody psi

/-- Hughes's OwnerModuliHyps.bandEst, with just the Mertens imports. -/
theorem bands : Moduli.BandEst :=
  (MertensV3.Transfer.partialSummation MertensV3.corePins Band.vsumPins).2.2
    (MertensV3.first_of (MertensV3.factorialBounds_of MertensV3.corePins)
      (MertensV3.legendreComparison_of (MertensV3.correctionPins_of MertensV3.corePins))
      (MertensV3.correctionBound_of (MertensV3.correctionPins_of MertensV3.corePins)))

theorem h2 : OMA.R_arxiv_2401_00270_R2.H2 :=
  Model.h2 ap AuditFundLemma.lower DyadicPrimesJob.dyadic_real bands

end BCC.Progressions


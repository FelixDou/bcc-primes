import AuditBox
import AuditCompose

/-!
Outside audit of Box, part 2: the three closed LWW stages composed.

* `cc_nonneg`, `cx_nonneg`: the constant `CxB2` is nonnegative under the hypotheses of `DirtyNorm`
 (the kernel bound forces `Cc ≥ 0`).
* `dirtyNorm_closed`: (eq:dirtynorm) for every mask pair `(St, I) ≠ (∅, ∅)`, on the paper's matrix
 (goodness `Good X k`, kernel `kPsi`), from Dirty's `DirtyNorm` with its two named comparison
 hypotheses supplied by Box's `B2Col` and `B2Row`. No named hypothesis is left; the constant is
 `16 ηm² ψm max(1, v0⁻¹)^K √(K+1) + 16 (2Ct+1) Cc + CxB2 K v0 Ct Cc`.
* `moment_bound_clean_only`: the starting inequality of thm:moment (lines 815–817) from the three stages,
 whose only remaining matrix input is the clean bound `IsBound M_B^{∅,∅} cClean` (lem:clean).
Every term is a closed proof; nothing is assumed beyond the displayed hypotheses.
-/

open Reg Count Dirty

namespace AuditBoxCompose

theorem cc_nonneg (k : Kern) (L A0 Cc : ℝ) (hY : 1 ≤ k.Y) (hL : 0 < L)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y) :
    0 ≤ Cc := by
  have h0 := le_trans (norm_nonneg _) (hcc (0, 0) (0, 0) 0 0 0)
  have hLp : 0 < L ^ (3 * A0) := Real.rpow_pos_of_pos hL _
  have hYp : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  by_contra hneg
  push_neg at hneg
  have : Cc * L ^ (3 * A0) / k.Y < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hLp) hYp
  linarith

theorem cx_nonneg (K : ℕ) (v0 Ct Cc : ℝ) (hCt : 0 ≤ Ct) (hCc : 0 ≤ Cc) :
    0 ≤ BoxB2.CxB2 K v0 Ct Cc := by
  unfold BoxB2.CxB2
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc) (by positivity))
    (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)

theorem dirtyNorm_closed (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct : ℝ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (B : ℕ) (hB : 1 ≤ B)
    (heps : (B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1) :
    ∀ (St I : Finset (Fin X.K)), ¬ (St = ∅ ∧ I = ∅) →
      IsBound (MB (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) St I B)
        ((16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K * Real.sqrt ((X.K : ℝ) + 1) +
            16 * (2 * Ct + 1) * Cc + BoxB2.CxB2 X.K v0 Ct Cc) *
          (Real.sqrt ((B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ + (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))) +
            (B : ℝ) ^ X.K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ))))) :=
  AuditDirty.dirtyNorm X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) (Good X k)
    hBand hv0 hV hf hw hη hψ (fun s hs => hs.2) hY hL hCt
    (cx_nonneg X.K v0 Ct Cc hCt (cc_nonneg k L A0 Cc hY hL hcc)) hcc hct B hB heps
    (fun St I hI t => AuditBox.b2Col X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct B St I hI t)
    (fun St I hSt s => AuditBox.b2Row X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct B St I hSt s)

theorem moment_bound_clean_only (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct cClean : ℝ) (R : ℕ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1)
    (hclean : IsBound (MB (setup X) (AuditCompose.AAA X k) ∅ ∅ (X.K * R)) cClean) :
    ‖moment (setup X) (AuditCompose.AAA X k) R‖ ≤
      (cClean + ((2 ^ X.K) ^ 2 - 1) *
        AuditCompose.Cdirty X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) R) ^ (2 * R) :=
  AuditCompose.moment_bound X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) cClean R
    hBand hv0 hV hf hw hη hψ hY hL hCt
    (cx_nonneg X.K v0 Ct Cc hCt (cc_nonneg k L A0 Cc hY hL hcc)) hcc hct hB heps
    (fun St I hI t => AuditBox.b2Col X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct (X.K * R) St I hI t)
    (fun St I hSt s => AuditBox.b2Row X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct (X.K * R) St I hSt s)
    hclean

end AuditBoxCompose

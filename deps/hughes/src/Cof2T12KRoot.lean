import Cof2T12K

/-! Local proof: `Cof2Plan.T12TypeI` from `Cof2T12.T12Wrap`, `Cof2T12.T12Classes`,
`Cof2T12.T12Log` and the corrected `Cof2T12K.T12Weights` (in this order; `κ < 1` from `0 < θ`, `2θ + 3κ < 1`);
`C3 = C2 + 1`. `ApBody` is not used. -/

namespace Cof2T12KRoot

open Dirty EngineEnd Finset Cof2Plan Cof2T12

theorem t12typeI (hW : T12Wrap) (hC : T12Classes) (hL : T12Log) (hG : Cof2T12K.T12Weights) :
    Cof2Plan.T12TypeI := by
  intro hTI _hAp hV
  obtain ⟨C2, hC2⟩ := hW hTI hV
  refine ⟨C2 + 1, ?_⟩
  intro c κ θ fa K0 B1 hc hκ hθ hθκ hfa hK0 hB1 Cflat hCflat hCB ν hν
  obtain ⟨Ct, x1, hCt, hU⟩ := hC2 c κ θ fa K0 B1 hc hκ hθ hθκ hfa hK0 hB1 Cflat hCflat hCB ν hν
  obtain ⟨Ncl, x2, hNcl, hCl⟩ := hC fa ν hfa hν
  obtain ⟨Nlog, Ce, x3, hNlog, hCe, hLg⟩ :=
    hL c κ θ C2 B1 fa K0 hc hκ hθ hθκ hB1 hfa hK0 Cflat hCflat ν hν
  obtain ⟨x4, hG4⟩ := hG κ fa ν hκ (by linarith) hfa hν
  refine ⟨Ncl * Ct + (Nlog * Ct + Ce), max (max x1 x2) (max (max x3 x4) 3), ?_⟩
  intro x hx X hXK ξ γ w hB hξ hγ hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx4 : x4 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx5 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxnn : 0 ≤ x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hx5
  have hLpos : 0 < Real.log x := by linarith
  have hUnif := hU x hx1 X hXK hB
  obtain ⟨g1, g2, g3, g4⟩ := hG4 x hx4
  have hR : 0 ≤ (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_nonneg (Real.rpow_nonneg hLpos.le _) _
  have hpow : Real.log x ^ C2 ≤ Real.log x ^ (C2 + 1) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP1 : 0 ≤ Real.log x ^ (C2 + 1) := Real.rpow_nonneg hLpos.le _
  set R := (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) with hRdef
  set P := Real.log x ^ (C2 + 1) with hPdef
  have hA : 0 ≤ Ncl * Ct * x * P * R := by positivity
  have hBnn : 0 ≤ (Nlog * Ct + Ce) * x * P * R := by
    have : 0 ≤ Nlog * Ct + Ce := by positivity
    positivity
  have one : ∀ W : ℕ → ℝ, WOK x fa ν W →
      ‖TI X ξ γ fa ν x (fun _ => 1) W - MT X ξ γ fa ν x (fun _ => 1) W (Real.log x ^ B1)‖ ≤
        (Ncl * Ct + (Nlog * Ct + Ce)) * x * P * R := by
    intro W hWok
    have h := hCl x hx2 X ξ γ W (Real.log x ^ B1) _ hξ hγ hWok hUnif
    have hm : Ncl * (Ct * x * Real.log x ^ C2 * R) ≤ Ncl * Ct * x * P * R := by
      have : Ct * x * Real.log x ^ C2 * R ≤ Ct * x * P * R := by
        have hcx : 0 ≤ Ct * x := mul_nonneg hCt hxnn
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcx) hR
      calc Ncl * (Ct * x * Real.log x ^ C2 * R) ≤ Ncl * (Ct * x * P * R) :=
            mul_le_mul_of_nonneg_left this hNcl
        _ = Ncl * Ct * x * P * R := by ring
    calc _ ≤ Ncl * (Ct * x * Real.log x ^ C2 * R) := h
      _ ≤ Ncl * Ct * x * P * R := hm
      _ ≤ Ncl * Ct * x * P * R + (Nlog * Ct + Ce) * x * P * R := le_add_of_nonneg_right hBnn
      _ = (Ncl * Ct + (Nlog * Ct + Ce)) * x * P * R := by ring
  refine ⟨?_, one _ g2, one _ g3, one _ (g4 w hw1 hw2)⟩
  have h := hLg x hx3 X hXK ξ γ (W1a x κ fa ν) Ct hB hξ hγ g1 hCt hUnif
  calc _ ≤ (Nlog * Ct + Ce) * x * P * R := h
    _ ≤ Ncl * Ct * x * P * R + (Nlog * Ct + Ce) * x * P * R := le_add_of_nonneg_left hA
    _ = (Ncl * Ct + (Nlog * Ct + Ce)) * x * P * R := by ring

end Cof2T12KRoot

import MainM2Bound
import M2Scalar362

namespace M2Proof362
open M2Scalar362

theorem bound : MainM2.Bound := by
  constructor
  · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp,
      by norm_num, ?_, ?_, by norm_num, by norm_num,
      Real.rpow_natCast, by norm_num, by norm_num, by norm_num,
      by norm_num [Real.rpow_neg_one]⟩
    · intro x hx
      exact Real.zero_rpow hx
    · intro J K
      positivity
    · intro R hR
      have hRp : 0 < R := by omega
      have he : 0 < (1 : ℝ) / (2 * R) := by positivity
      exact ⟨he, Real.zero_rpow (ne_of_gt he), zero_pow (by omega)⟩
  · intro K A0 C theta cY ctheta Cl Cd hA0 hC ht hcY hct hCl hCd
      L f Y J R hL hf hY hR hfc hlog
    have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hfp : 0 < f := lt_of_lt_of_le zero_lt_one hf
    have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
    have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hck : 0 ≤ C * (K : ℝ) := mul_nonneg hC hk
    have hlog2 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hlogtwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hb := krpow_le K R L C hLp.le hR
    let H : ℝ := (K : ℝ) ^ K
    let D : ℝ := cY ^ (1 / 20 : ℝ)
    let T : ℝ := L ^ (theta - A0)
    let Q : ℝ := Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹)
    let E : ℝ := L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hD : 0 ≤ D := Real.rpow_nonneg hcY.le _
    have hT : 0 ≤ T := Real.rpow_nonneg hLp.le _
    have hQ : 0 ≤ Q := Real.sqrt_nonneg _
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have heL : 1 ≤ L ^ (C * K + 3 * A0 + 1) :=
      Real.one_le_rpow hL (by linarith)
    have hfe : f ^ (-(1 / 20 : ℝ)) ≤ E := by
      dsimp [E]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hfp.le _) heL
    have hYf : Y ^ (-(1 / 20 : ℝ)) ≤ D * f ^ (-(1 / 20 : ℝ)) :=
      transfer f Y cY hfp hYp.le hcY hfc
    have hYfe : Y ^ (-(1 / 20 : ℝ)) ≤ D * E :=
      hYf.trans (mul_le_mul_of_nonneg_left hfe hD)
    have hclean1 : L ^ (-A0) * Real.log (2 * Y) ≤ (Real.log 2 + ctheta) * T := by
      have htL := Real.one_le_rpow hL ht
      have hlog' : Real.log (2 * Y) ≤ (Real.log 2 + ctheta) * L ^ theta := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hYp)]
        nlinarith only [hlog, mul_le_mul_of_nonneg_left htL hlogtwo]
      calc
        _ ≤ L ^ (-A0) * ((Real.log 2 + ctheta) * L ^ theta) :=
          mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg hLp.le _)
        _ = (Real.log 2 + ctheta) * T := by
          dsimp [T]
          rw [mul_left_comm, ← Real.rpow_add hLp]
          congr 2
          ring
    have hclean2 : Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) ≤ 40 * D * E := by
      calc
        _ ≤ Y ^ (-(0.1 : ℝ)) * (40 * Y ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left (log2_mul_small Y hY) (Real.rpow_nonneg hYp.le _)
        _ = 40 * Y ^ (-(1 / 20 : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add hYp]
          norm_num
        _ ≤ 40 * (D * E) := mul_le_mul_of_nonneg_left hYfe (by norm_num)
        _ = 40 * D * E := by ring
    have hclean3 : (1 + L ^ (3 * A0)) * f⁻¹ ≤ 2 * E := by
      have hf' : f⁻¹ ≤ f ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
      have hL' : L ^ (3 * A0) ≤ L ^ (C * K + 3 * A0 + 1) :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      have hL'' : 1 + L ^ (3 * A0) ≤ 2 * L ^ (C * K + 3 * A0 + 1) := by linarith
      dsimp [E]
      calc
        _ ≤ (2 * L ^ (C * K + 3 * A0 + 1)) * f ^ (-(1 / 20 : ℝ)) :=
          mul_le_mul hL'' hf' (inv_nonneg.mpr hfp.le) (by positivity)
        _ = _ := by ring
    have hdirtysqrt : Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹
          + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
        ≤ Real.sqrt (K : ℝ) * Q + Real.sqrt H * E := by
      have hs1 : Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹)
          = Real.sqrt (K : ℝ) * Q := by
        rw [Nat.cast_mul, mul_assoc, Real.sqrt_mul hk]
      have hs2 : Real.sqrt (((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
          ≤ Real.sqrt H * E := by
        calc
          _ ≤ Real.sqrt ((H * L ^ (C * K)) * f ^ (-(1 / 4 : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hfp.le _))
          _ = Real.sqrt H * (L ^ ((C * K) / 2) * f ^ (-(1 / 8 : ℝ))) := by
            rw [mul_assoc, Real.sqrt_mul hH, Real.sqrt_mul (Real.rpow_nonneg hLp.le _),
              sqrt_rpow L _ hLp.le, sqrt_rpow f _ hfp.le]
            norm_num
          _ ≤ Real.sqrt H * E := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg H)
            exact mul_le_mul
              (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
              (Real.rpow_le_rpow_of_exponent_le hf (by norm_num))
              (Real.rpow_nonneg hfp.le _) (Real.rpow_nonneg hLp.le _)
      calc
        _ ≤ Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹)
            + Real.sqrt (((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ))) :=
          sqrt_add_bound _ _ (by positivity) (by positivity)
        _ ≤ _ := by rw [hs1]; exact add_le_add le_rfl hs2
    have hdirtytail : ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0)
          * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))) ≤ H * (1 + D) * E := by
      have hsum : f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))
          ≤ (1 + D) * f ^ (-(1 / 20 : ℝ)) := by
        have hf' := Real.rpow_le_rpow_of_exponent_le hf (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 20 : ℝ))
        have hYf' : Y ^ (-(0.05 : ℝ)) ≤ D * f ^ (-(1 / 20 : ℝ)) := by convert hYf using 1 <;> norm_num
        nlinarith only [hf', hYf']
      have hprod : ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0)
          ≤ H * L ^ (C * K + 3 * A0 + 1) := by
        calc
          _ ≤ (H * L ^ (C * K)) * L ^ (3 * A0) :=
            mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hLp.le _)
          _ = H * L ^ (C * K + 3 * A0) := by rw [mul_assoc, ← Real.rpow_add hLp]
          _ ≤ H * L ^ (C * K + 3 * A0 + 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hH
      calc
        _ ≤ (H * L ^ (C * K + 3 * A0 + 1)) * ((1 + D) * f ^ (-(1 / 20 : ℝ))) :=
          mul_le_mul hprod hsum (by positivity) (by positivity)
        _ = H * (1 + D) * E := by dsimp [E]; ring
    constructor
    · positivity
    · have hTsum : T ≤ T + Q + E := by linarith
      have hQsum : Q ≤ T + Q + E := by linarith
      have hEsum : E ≤ T + Q + E := by linarith
      have hc1 : 0 ≤ Real.log 2 + ctheta := by linarith
      have hc2 : 0 ≤ 40 * D := by positivity
      have hc3 : 0 ≤ H * (1 + D) := by positivity
      have hclean := add_le_add (add_le_add hclean1 hclean2) hclean3
      have hdirty := add_le_add hdirtysqrt hdirtytail
      have hclean' : L ^ (-A0) * Real.log (2 * Y)
          + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹
          ≤ (Real.log 2 + ctheta + 40 * D + 2) * (T + Q + E) := by
        calc
          _ ≤ (Real.log 2 + ctheta) * T + 40 * D * E + 2 * E := hclean
          _ ≤ (Real.log 2 + ctheta) * (T + Q + E)
              + (40 * D) * (T + Q + E) + 2 * (T + Q + E) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTsum hc1)
              (mul_le_mul_of_nonneg_left hEsum hc2))
              (mul_le_mul_of_nonneg_left hEsum (by norm_num))
          _ = _ := by ring
      have hdirty' : Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹
          + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
          + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0)
          * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ)))
          ≤ (Real.sqrt (K : ℝ) + Real.sqrt H + H * (1 + D)) * (T + Q + E) := by
        calc
          _ ≤ Real.sqrt (K : ℝ) * Q + Real.sqrt H * E + H * (1 + D) * E := hdirty
          _ ≤ Real.sqrt (K : ℝ) * (T + Q + E) + Real.sqrt H * (T + Q + E)
              + (H * (1 + D)) * (T + Q + E) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQsum (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_left hEsum (Real.sqrt_nonneg _)))
              (mul_le_mul_of_nonneg_left hEsum hc3)
          _ = _ := by ring
      have hfinal := add_le_add (mul_le_mul_of_nonneg_left hclean' hCl)
        (mul_le_mul_of_nonneg_left hdirty' hCd)
      simpa only [← mul_assoc, ← add_mul] using hfinal

end M2Proof362

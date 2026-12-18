import Ls905Algebra

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1500000

lemma sqrt_cap (c : ℝ) (hc : 0 ≤ c) : Real.sqrt c ≤ max 1 c := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rcases le_total c 1 with h | h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h]
    nlinarith

lemma root_factor (R Z q : ℝ) (hR : 0 ≤ R) (hZ : 0 ≤ Z)
    (hq : 0 ≤ q) (hqR : q ≤ 2 * R) :
    Real.sqrt ((Z + 2 * q ^ 2) * Z) ≤ Z + 3 * R * Real.sqrt Z := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hq2 : 2 * q ^ 2 ≤ 8 * R ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hq2 hZ
  have he := root_certificate R Z (Real.sqrt Z)
  rw [Real.sq_sqrt hZ, sub_self, mul_zero, add_zero] at he
  have hp : 0 ≤ 6 * R * Z * Real.sqrt Z + R ^ 2 * Z := by positivity
  nlinarith

lemma D_bound (x cA f B R : ℝ) (Y H : ℕ)
    (hx : 0 < x) (hc : 0 < cA) (hf : 1 ≤ f) (hR : 1 ≤ R) (hY : 1 ≤ Y)
    (hYB : (Y : ℝ) ≤ B) (hfY : f < 2 * (Y : ℝ))
    (hYH : (Y : ℝ) * H ≤ cA * x) :
    D R Y H ≤ 9 * max 1 cA *
      (R * Real.sqrt x + Real.sqrt (x * B) + x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹) := by
  have hRp : 0 < R := by linarith
  have hYp : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hfp : 0 < f := by linarith
  have hB : 0 ≤ B := hYp.le.trans hYB
  have hb : 0 ≤ max 1 cA := by positivity
  have hcb : cA ≤ max 1 cA := le_max_right _ _
  have hsbc := sqrt_cap cA hc.le
  have hfroot : f ^ (-(1 / 2 : ℝ)) = (Real.sqrt f)⁻¹ := by
    rw [Real.rpow_neg hfp.le, ← Real.sqrt_eq_rpow]
  have hsfp : 0 < Real.sqrt f := Real.sqrt_pos.mpr hfp
  have hsYp : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYp
  have hq : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
  have hy := root_factor R (Y : ℝ) (⌊2 * R⌋₊ : ℝ) hRp.le hYp.le (by positivity) hq
  have hh := root_factor R (H : ℝ) (⌊2 * R⌋₊ : ℝ) hRp.le hH (by positivity) hq
  have ht1 : R⁻¹ * ((Y : ℝ) * H) ≤ max 1 cA * (x * R⁻¹) := by
    calc
      _ ≤ R⁻¹ * (cA * x) := mul_le_mul_of_nonneg_left hYH (inv_nonneg.mpr hRp.le)
      _ ≤ R⁻¹ * (max 1 cA * x) := by gcongr
      _ = _ := by ring
  have ht2 : (Y : ℝ) * Real.sqrt H ≤ max 1 cA * Real.sqrt (x * B) := by
    calc
      _ = Real.sqrt ((Y : ℝ) * ((Y : ℝ) * H)) := by
        rw [show (Y : ℝ) * ((Y : ℝ) * H) = (Y : ℝ) ^ 2 * H by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hYp.le]
      _ ≤ Real.sqrt (cA * (x * B)) := by
        apply Real.sqrt_le_sqrt
        calc (Y : ℝ) * ((Y : ℝ) * H) ≤ (Y : ℝ) * (cA * x) :=
              mul_le_mul_of_nonneg_left hYH hYp.le
          _ ≤ cA * (x * B) := by nlinarith [mul_nonneg (sub_nonneg.mpr hYB) (mul_nonneg hc.le hx.le)]
      _ = Real.sqrt cA * Real.sqrt (x * B) := Real.sqrt_mul hc.le _
      _ ≤ _ := mul_le_mul_of_nonneg_right hsbc (Real.sqrt_nonneg _)
  have hsff : Real.sqrt f ≤ 2 * Real.sqrt (Y : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hYp.le]
    nlinarith
  have ht3 : (H : ℝ) * Real.sqrt Y ≤ 2 * max 1 cA * (x * f ^ (-(1 / 2 : ℝ))) := by
    rw [hfroot, ← div_eq_mul_inv, ← mul_div_assoc]
    apply (le_div_iff₀ hsfp).mpr
    have h1 := mul_le_mul_of_nonneg_left hsff (show 0 ≤ (H : ℝ) * Real.sqrt Y by positivity)
    have hsY := Real.sq_sqrt hYp.le
    have he : (H : ℝ) * Real.sqrt Y * (2 * Real.sqrt Y) = 2 * ((Y : ℝ) * H) := by
      nlinarith [congrArg (fun z : ℝ => (2 * (H : ℝ)) * z) hsY]
    have hcx := mul_le_mul_of_nonneg_right hcb hx.le
    nlinarith
  have ht4 : Real.sqrt (Y : ℝ) * Real.sqrt H ≤ max 1 cA * Real.sqrt x := by
    calc
      _ = Real.sqrt ((Y : ℝ) * H) := (Real.sqrt_mul hYp.le _).symm
      _ ≤ Real.sqrt (cA * x) := Real.sqrt_le_sqrt hYH
      _ = Real.sqrt cA * Real.sqrt x := Real.sqrt_mul hc.le _
      _ ≤ _ := mul_le_mul_of_nonneg_right hsbc (Real.sqrt_nonneg _)
  calc
    D R Y H ≤ R⁻¹ * ((Y : ℝ) + 3 * R * Real.sqrt Y) *
        ((H : ℝ) + 3 * R * Real.sqrt H) := by
      unfold D
      exact mul_le_mul (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hRp.le)) hh
        (Real.sqrt_nonneg _) (by positivity)
    _ = R⁻¹ * ((Y : ℝ) * H) + 3 * (Y : ℝ) * Real.sqrt H +
        3 * (H : ℝ) * Real.sqrt Y + 9 * R * Real.sqrt Y * Real.sqrt H := by
      simpa only [one_div] using expand_roots R Y H (Real.sqrt Y) (Real.sqrt H) hRp.ne'
    _ ≤ max 1 cA * (x * R⁻¹) + 3 * (max 1 cA * Real.sqrt (x * B)) +
        6 * (max 1 cA * (x * f ^ (-(1 / 2 : ℝ)))) +
        9 * (max 1 cA * (R * Real.sqrt x)) := by
      have ht4' := mul_le_mul_of_nonneg_left ht4 (show 0 ≤ 9 * R by positivity)
      nlinarith
    _ ≤ _ := by
      have h1 : 0 ≤ max 1 cA * (x * R⁻¹) := by positivity
      have h2 : 0 ≤ max 1 cA * Real.sqrt (x * B) := by positivity
      have h3 : 0 ≤ max 1 cA * (x * f ^ (-(1 / 2 : ℝ))) := by positivity
      nlinarith

end
end Ls905

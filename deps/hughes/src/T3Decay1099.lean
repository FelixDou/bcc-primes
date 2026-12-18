import Cof2T3
set_option maxHeartbeats 600000
noncomputable section
open Finset Real Filter
namespace CofT3Decay1099

lemma log_power_le_id (B : ℝ) : ∀ᶠ x : ℝ in atTop, log x ^ B ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with x hx hx0
  have hh : |log x ^ B| ≤ x := by
    simpa only [rpow_one, Real.norm_eq_abs, abs_of_nonneg hx0, one_mul] using hx
  exact (le_abs_self _).trans hh

lemma window_bound (htau : Cof2T3.T3Tau) (A : ℝ) (hA : 0 < A) (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) :
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
      let D := log x ^ (2*A+20)
      2 ≤ D ∧ D ≤ x ∧ ∀ Y H : ℝ, x ≤ Y → Y ≤ 2*x → 0 ≤ H → H ≤ 2*x/D → H ≤ Y →
      (∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (n.divisors.card:ℝ)*
        ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)) ≤ C*x*log x ^ (-A-2) := by
  obtain ⟨C0,Y0,hT⟩ := htau fa ν hfa
  obtain ⟨xD,hxD⟩ := eventually_atTop.mp (log_power_le_id (2*A+20))
  refine ⟨768*|C0|, max xD (max Y0 (exp 2)), by positivity, ?_⟩
  intro x hx
  have hxe : exp 2 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxY0 : Y0 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxD' : xD ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := (exp_pos 2).trans_le hxe
  have hx2 : 2 ≤ x := by have h := add_one_le_exp (2:ℝ); linarith
  have hL2 : 2 ≤ log x := by simpa using log_le_log (exp_pos 2) hxe
  have hL : 0 < log x := by linarith
  let D := log x ^ (2*A+20)
  have hDpos : 0 < D := rpow_pos_of_pos hL _
  have hD2 : 2 ≤ D := by
    have hh := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log x) (by linarith : (1:ℝ) ≤ 2*A+20)
    rw [rpow_one] at hh
    exact hL2.trans hh
  refine ⟨hD2, hxD x hxD', ?_⟩
  intro Y H hYlo hYhi hH hHhi hHY
  have hYpos : 0 < Y := hx0.trans_le hYlo
  have hLY : 0 ≤ log Y := log_nonneg (by linarith)
  have hlog : log Y ≤ 2*log x := by
    have hYsq : Y ≤ x*x := by nlinarith
    have hh := log_le_log hYpos hYsq
    rw [log_mul hx0.ne' hx0.ne'] at hh
    linarith
  have hpLog : log Y ^ (15/2:ℝ) ≤ 256*(log x)^8 := by
    calc
      _ ≤ (2*log x) ^ (15/2:ℝ) := rpow_le_rpow hLY hlog (by norm_num)
      _ ≤ (2*log x) ^ (8:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := by norm_cast; ring
  let Q := log x ^ (-(A+10))
  have hQ : 0 < Q := rpow_pos_of_pos hL _
  have hDQ : D*Q^2 = 1 := by
    dsimp [D,Q]
    rw [← rpow_mul_natCast hL.le, ← rpow_add hL]
    convert rpow_zero (log x) using 1 <;> congr 1 <;> ring
  have hHD : H*D ≤ 2*x := (le_div_iff₀ hDpos).mp hHhi
  have hplus : (H+1)*D ≤ 3*x := by have hh := hxD x hxD'; change D ≤ x at hh; nlinarith
  have harg : ((H+1)*Y)*D ≤ 6*x^2 := by
    have hh := mul_le_mul hplus hYhi (by linarith : 0 ≤ Y) (by positivity : 0 ≤ 3*x)
    nlinarith
  have hBident : (3*x*Q)^2*D = 9*x^2 := by nlinarith [hDQ]
  have hBsquare : (H+1)*Y ≤ (3*x*Q)^2 := by
    apply (mul_le_mul_iff_right₀ hDpos).mp
    rw [mul_comm D ((H+1)*Y), mul_comm D ((3*x*Q)^2), hBident]
    nlinarith [sq_nonneg x]
  have hroot : sqrt ((H+1)*Y) ≤ 3*x*Q :=
    sqrt_le_iff.mpr ⟨by positivity, hBsquare⟩
  have hτ := hT Y H (hxY0.trans hYlo) hH hHY
  have hτ' : (∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (n.divisors.card:ℝ)*
        ((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)) ≤ |C0| *sqrt ((H+1)*Y)*log Y^(15/2:ℝ) :=
    hτ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C0) (sqrt_nonneg _)) (rpow_nonneg hLY _))
  have hp : Q*(log x)^8 = log x^(-A-2) := by
    have hh : Q*log x^(8:ℝ) = log x^(-A-2) := by
      dsimp [Q]
      rw [← rpow_add hL]
      congr 1
      ring
    have hn : log x^(8:ℝ) = (log x)^8 := by norm_cast
    rwa [hn] at hh
  calc
    _ ≤ |C0| *sqrt ((H+1)*Y)*log Y^(15/2:ℝ) := hτ'
    _ ≤ |C0| *(3*x*Q)*(256*(log x)^8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot (abs_nonneg _)) hpLog
        (rpow_nonneg hLY _) (by positivity)
    _ = (768*|C0|)*x*(Q*(log x)^8) := by ring
    _ = _ := by rw [hp]

end CofT3Decay1099

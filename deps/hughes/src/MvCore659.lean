import MvPlan
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace MV659
open scoped BigOperators
open Complex ArcsMV

theorem phase_formula (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) = exp (((Real.log (n : ℝ) : ℂ) * I) * t) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  congr 1
  ring

theorem phase_norm (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [phase_formula n hn t]
  simp only [Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, sub_self, Real.exp_zero]

theorem phase_pair (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) * (starRingEnd ℂ) ((m : ℂ) ^ ((t : ℂ) * I)) =
      exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)) := by
  rw [phase_formula n hn t, phase_formula m hm t, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

theorem phase_continuous (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun t : ℝ => (n : ℂ) ^ ((t : ℂ) * I)) := by
  simp_rw [phase_formula n hn]
  fun_prop

theorem poly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  unfold dpoly
  apply continuous_finset_sum
  intro n hn
  exact continuous_const.mul (phase_continuous n (Finset.mem_Icc.mp hn).1)

theorem norm_exp_integral (c A B : ℝ) (hc : c ≠ 0) :
    ‖∫ t in A..B, Complex.exp (((c : ℂ) * I) * t)‖ ≤ 2 / |c| := by
  rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hc) I_ne_zero), norm_div]
  have hu (t : ℝ) : ‖Complex.exp (((c : ℂ) * I) * t)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hnum : ‖Complex.exp (((c : ℂ) * I) * B) -
      Complex.exp (((c : ℂ) * I) * A)‖ ≤ (2 : ℝ) := by
    calc _ ≤ ‖Complex.exp (((c : ℂ) * I) * B)‖ +
        ‖Complex.exp (((c : ℂ) * I) * A)‖ := norm_sub_le _ _
      _ = 2 := by rw [hu, hu]; norm_num
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] using div_le_div_of_nonneg_right hnum (norm_nonneg ((c : ℂ) * I))

theorem square_expansion (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖dpoly N a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (a n * (starRingEnd ℂ) (a m)) *
          exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [dpoly, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul]
  calc
    _ = (a n * (starRingEnd ℂ) (a m)) *
        ((n : ℂ) ^ ((t : ℂ) * I) * (starRingEnd ℂ) ((m : ℂ) ^ ((t : ℂ) * I))) := by ring
    _ = _ := by rw [phase_pair n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1]

theorem empty_pin (a : ℕ → ℂ) (t : ℝ) : dpoly 0 a t = 0 := by simp [dpoly]
theorem one_pin (a : ℕ → ℂ) (t : ℝ) : dpoly 1 a t = a 1 := by simp [dpoly]
theorem one_integral (a : ℕ → ℂ) (T0 T : ℝ) :
    (∫ t in T0..T0 + T, ‖dpoly 1 a t‖ ^ 2) = T * ‖a 1‖ ^ 2 := by
  simp [one_pin, intervalIntegral.integral_const, smul_eq_mul]

end MV659

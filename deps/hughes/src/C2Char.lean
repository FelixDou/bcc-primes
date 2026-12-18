import CleanC2
import RegBound

namespace C2P
open CleanC2 MeasureTheory Set
open scoped BigOperators

lemma e_zero : e 0 = 1 := by simp [e]
lemma e_add (s t : ℝ) : e (s+t) = e s * e t := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]
lemma e_star (t : ℝ) : star (e t) = e (-t) := by
  simp [e, ← Complex.exp_conj, map_mul, map_ofNat]
lemma e_norm (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]
lemma e_cont : Continuous e := by unfold e; fun_prop
lemma phase_cont (a b : ℤ) : Continuous (phase b a) := by
  unfold phase
  exact e_cont.comp (by fun_prop)
lemma phase_norm (a b : ℤ) (t : ℝ) : ‖phase b a t‖ = 1 := e_norm _
lemma phase_split (a b : ℤ) (t : ℝ) :
    phase b a t = star (e (t * (b : ℝ))) * e (t * (a : ℝ)) := by
  rw [e_star, ← e_add]
  unfold phase
  congr 1
  push_cast
  ring

lemma integral_char (n : ℤ) :
    (∫ t in Ico (0:ℝ) 1, e (t * (n:ℝ))) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n; simp [e_zero, integral_const, Real.volume_Ico]
  · rw [if_neg hn, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have hc : (2 * (Real.pi:ℂ) * Complex.I * (n:ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hn)
    have he : (fun t : ℝ => e (t * (n:ℝ))) =
        fun t : ℝ => Complex.exp ((2 * (Real.pi:ℂ) * Complex.I * (n:ℂ)) * (t:ℂ)) := by
      funext t; unfold e; push_cast; congr 1; ring
    rw [he, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have htop : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (n:ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I n using 1 <;> congr 1 <;> ring
    rw [htop]; simp
lemma integral_phase (a b : ℤ) :
    (∫ t in Ico (0:ℝ) 1, phase b a t) = if a = b then 1 else 0 := by
  simpa [phase, sub_eq_zero] using integral_char (a-b)

lemma integral_phase_Icc (a b : ℤ) :
    (∫ t in Icc (0:ℝ) 1, phase b a t) = if a = b then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact integral_phase a b

end C2P

import HeadPins602

namespace Pins648
open Reg Count Dirty Engine EngineEnd EngineHead MeasureTheory
open EngineHeadPins602

theorem full_arc : M1 1 1 1 = Set.Ico (0 : ℝ) 1 := by
  ext θ
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, 1, 0, by decide, ?_, by decide, ?_⟩
    · norm_num
    · have hr := abs_sub_round θ
      norm_num [dZ] at hr ⊢
      linarith

theorem full_arc_nu : M1nu 1 1 1 (-1) = Set.Ico (0 : ℝ) 1 := by
  ext θ
  simp only [M1nu, Set.mem_ofPred_eq, full_arc, Set.mem_Ico]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro h
    exact ⟨h.1, h.2, Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem cmp_fixture (n : ℤ) : cmpNu 1 1 1 (-1) n = if n = 0 then 1 else 0 := by
  unfold cmpNu
  rw [full_arc_nu, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn]
    have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hn)
    have he : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
      simpa only [mul_comm] using Complex.exp_int_mul_two_pi_mul_I n
    have hf : (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))) =
        (fun θ : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * θ)) := by
      funext θ
      congr 1
      ring
    rw [hf, integral_exp_mul_complex hc]
    simp [he]

theorem hnu_fixture (t : ℤ) (a b : ℕ) :
    Hnu kernel 1 1 (-1) t a b =
      ((2 + (t : ℂ)) / 4) * (if t + (a : ℤ) - b = 0 then 1 else 0) := by
  unfold Hnu
  rw [show kernel.Y = 1 from rfl, cmp_fixture]
  norm_num [kernel, sub_eq_add_neg, add_assoc, div_neg]

end Pins648

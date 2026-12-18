import MsPlan
namespace PrimProbe732
open Finset
lemma char_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  apply MulChar.ext
  intro u
  have hu : u = 1 := by
    apply Units.ext
    have hne : (u : ZMod 2) ≠ 0 := Units.ne_zero u
    generalize heq : (u : ZMod 2) = v at *
    fin_cases v
    · exact (hne rfl).elim
    · rfl
  subst u
  simp

lemma no_primitive_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  rw [char_two χ, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  norm_num

lemma primitive_bound (hs : ArcsMS.SWIK) (hm : ArcsMS.MuPNT) :
    ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (d : ℕ) (ψ : DirichletCharacter ℂ d), 1 ≤ d → ψ.IsPrimitive →
        ∀ y : ℝ, 2 ≤ y →
        ‖∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ n‖ ≤
          K * Real.sqrt d * y * Real.log y ^ (-B) := by
  intro B hB
  obtain ⟨Cs, hCs⟩ := hs B hB
  obtain ⟨Cm, hCm⟩ := hm B hB
  let K := max 0 (max Cs Cm)
  have hK : 0 ≤ K := le_max_left _ _
  have hsK : Cs ≤ K := (le_max_left Cs Cm).trans (le_max_right _ _)
  have hmK : Cm ≤ K := (le_max_right Cs Cm).trans (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  intro d ψ hd hp y hy
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log y ^ (-B) := Real.rpow_nonneg hlog.le _
  by_cases hd1 : d = 1
  · subst d
    have hψ : ∀ n : ℕ, ψ n = 1 := fun n => congrFun DirichletCharacter.modOne_eq_one n
    simp_rw [hψ, mul_one]
    have hcast : (∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
        ((∑ n ∈ Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    simpa using (hCm y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmK hy0) hpow)
  · have hd2 : d ≠ 2 := by
      intro h; subst d; exact no_primitive_two ψ hp
    have hd3 : 2 < d := by omega
    have hh := hCs d ψ hd3 hp y hy
    simp_rw [mul_comm (ψ _) _] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsK (Real.sqrt_nonneg _)) hy0) hpow)

end PrimProbe732

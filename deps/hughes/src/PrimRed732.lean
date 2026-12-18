import Coarse732
import Scalars732
namespace PrimProbe732

/-- The exact frozen PrimRed, with only the two original named inputs. -/
theorem main : ArcsMSPlan.PrimRed := by
  intro hs hm A hA
  obtain ⟨K, hK, hinput⟩ := primitive_bound hs hm (4*A) (by positivity)
  let c₀ := Real.log 4 ^ A
  let c₁ := K * (2:ℝ)^(4*A)
  let c₂ := (12*A)^(3*A)
  have hc₀ : 0 ≤ c₀ := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  refine ⟨c₀+c₁+c₂, ?_⟩
  intro x hx q χ hq hql
  change ‖sumChi χ x‖ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A)
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log x^(-A) := Real.rpow_nonneg hlog.le _
  by_cases hx4 : 4 ≤ x
  · have hh := coarse (4*A) K (by positivity) hK hinput q hq χ x hx4
    calc
      ‖sumChi χ x‖ ≤
          (K*(q:ℝ)*x*(Real.log x/2)^(-(4*A)) + x*(Real.sqrt (Real.sqrt x))⁻¹)*(q:ℝ)^2 := hh
      _ ≤ c₁*x*Real.log x^(-A) + c₂*x*Real.log x^(-A) := by
        rw [add_mul]
        exact add_le_add (small_scalar A K x q hA hK hx hql) (tail_scalar A x q hA hx hql)
      _ = (c₁+c₂)*x*Real.log x^(-A) := by ring
      _ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) hpow
  · calc
      ‖sumChi χ x‖ ≤ x := sum_trivial q hq χ x hx0
      _ ≤ c₀*x*Real.log x^(-A) := by
        have hsmall := small_endpoint A x hA hx (le_of_not_ge hx4)
        dsimp [c₀]
        nlinarith [mul_le_mul_of_nonneg_left hsmall hx0]
      _ ≤ (c₀+c₁+c₂)*x*Real.log x^(-A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0) hpow

end PrimProbe732

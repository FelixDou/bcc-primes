import CofPlan

namespace CofPlanPins1079
open CofPlan Finset

lemma scalar_mu : mu 1 = 1 ∧ mu 2 = -1 ∧ mu 3 = -1 ∧ mu 6 = 1 := by
  have hm : ArithmeticFunction.moebius 6 = 1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (show Nat.Coprime 2 3 by decide)
    norm_num [ArithmeticFunction.moebius_apply_prime] at h
    exact h
  norm_num [mu, hm, ArithmeticFunction.moebius_apply_prime]

lemma main : CofPlan.PlanPins := by
  have hd : (6:ℕ).divisors = {1,2,3,6} := by decide
  obtain ⟨h1,h2,h3,h6⟩ := scalar_mu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [conv, hd]
  · norm_num [eU, hd, muLe, h1, h2, h3, h6]
  · norm_num [eU, hd, muLe, h1, h2, h3, h6]
  · norm_num [eU, hd, muLe, h1, h2, h3, h6]
  · norm_num [eU, hd, muLe, h1, h2, h3, h6]
  · norm_num [eU, muLe, h1]
  · norm_num [eU, muLe]
  · intro U n
    by_cases h : (n:ℝ) ≤ U
    · simp only [muLe, muGt, h, not_lt.mpr h, ite_true, ite_false, add_zero]
    · simp only [muLe, muGt, h, lt_of_not_ge h, ite_false, ite_true, zero_add]
  · intros
    rfl

end CofPlanPins1079

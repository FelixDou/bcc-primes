import Cof2Plan
namespace Vaughan1079
open Cof2Plan Finset
set_option maxHeartbeats 800000
lemma cu_pin : cU 2 12 = Real.log 3 + Real.log 2 := by
  unfold cU
  have hd : Nat.divisors 12 = {1,2,3,4,6,12} := by decide
  rw [hd]
  have h3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 :=
    ArithmeticFunction.vonMangoldt_apply_prime (by decide)
  have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    calc ArithmeticFunction.vonMangoldt 4 = ArithmeticFunction.vonMangoldt (2^2) := rfl
         _ = ArithmeticFunction.vonMangoldt 2 := ArithmeticFunction.vonMangoldt_apply_pow (by decide)
         _ = Real.log 2 := ArithmeticFunction.vonMangoldt_apply_prime (by decide)
  have h6 : ¬IsPrimePow (6 : ℕ) := by decide
  have h12 : ¬IsPrimePow (12 : ℕ) := by decide
  have hv6 : ArithmeticFunction.vonMangoldt 6 = 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right h6]
  have hv12 : ArithmeticFunction.vonMangoldt 12 = 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right h12]
  norm_num [h3, h4, hv6, hv12]


lemma plan_pins : Cof2Plan.PlanPins := by
  unfold Cof2Plan.PlanPins
  refine ⟨by decide, cu_pin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(Nat.squarefree_and_prime_pow_iff_prime.mpr (by decide : Nat.Prime 5)).1, by decide, ?_⟩
    norm_num [Nat.primeFactors]
  · norm_num [Pfr, M0]
  · intro h
    exact Nat.squarefree_iff_prime_squarefree.mp h.1 5 (by decide) (by decide)
  · norm_num [Pfr, M0, Nat.primeFactors]
  · intros; rfl
  · intros; simp [TI]
end Vaughan1079

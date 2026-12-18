import Pins1093Base

/-! Conjuncts MU0..PP36 of `Cof2PlanPins2.PlanDefsPins` (n99). -/

namespace Pins1093

open Cof2Plan Finset

theorem d4 : Nat.divisors 4 = {1, 2, 4} := by decide
theorem d6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
theorem d9 : Nat.divisors 9 = {1, 3, 9} := by decide
theorem d12 : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
theorem d15 : Nat.divisors 15 = {1, 3, 5, 15} := by decide
theorem d21 : Nat.divisors 21 = {1, 3, 7, 21} := by decide
theorem d25 : Nat.divisors 25 = {1, 5, 25} := by decide
theorem d27 : Nat.divisors 27 = {1, 3, 9, 27} := by decide
theorem d35 : Nat.divisors 35 = {1, 5, 7, 35} := by decide
theorem d105 : Nat.divisors 105 = {1, 3, 5, 7, 15, 21, 35, 105} := by decide
theorem d2 : Nat.divisors 2 = {1, 2} := by decide
theorem d3 : Nat.divisors 3 = {1, 3} := by decide
theorem d5 : Nat.divisors 5 = {1, 5} := by decide
theorem d7 : Nat.divisors 7 = {1, 7} := by decide

theorem Pfr_zero (fa : ℕ) (ν : ℤ) (w : ℝ) : ¬ Pfr fa ν w 0 := fun h => not_squarefree_zero h.1
theorem Pfr_one (fa : ℕ) (ν : ℤ) (w : ℝ) : Pfr fa ν w 1 :=
  ⟨squarefree_one, Nat.coprime_one_left _, by simp⟩
theorem Pfr_p {fa : ℕ} {ν : ℤ} {w : ℝ} {p : ℕ} (hp : p.Prime) (hc : Nat.Coprime p (M0 fa ν))
    (hw : (p : ℝ) ≤ w) : Pfr fa ν w p := by
  refine ⟨hp.squarefree, hc, ?_⟩
  intro q hq
  rw [Nat.Prime.primeFactors hp, Finset.mem_singleton] at hq
  rw [hq]; exact hw

theorem MU0 : mu 0 = (0 : ℝ) := mu0
theorem MU1 : mu 1 = (1 : ℝ) := mu1
theorem MU2 : mu 2 = (-1 : ℝ) := mu2
theorem MU4 : mu 4 = (0 : ℝ) := mu4
theorem MU6 : mu 6 = (1 : ℝ) := mu6
theorem MU30 : mu 30 = (-1 : ℝ) := mu30
theorem M0a : M0 3 (-2) = 12 := by decide
theorem M0b : M0 3 (2) = 12 := by decide
theorem M0c : M0 1 (0) = 0 := by decide
theorem M0d : M0 0 (-2) = 0 := by decide
theorem M0e : M0 1 (-1) = 2 := by decide

theorem PF11 : Pfr 3 (-2) (6 : ℝ) 5 := Pfr_p (by norm_num) (by decide) (by norm_num)
theorem PF12 : ¬ (Pfr 3 (-2) (6 : ℝ) 3) := by
  intro h; have := h.2.1; revert this; decide
theorem PF13 : ¬ (Pfr 3 (-2) (6 : ℝ) 25) := by
  intro h
  exact Nat.squarefree_iff_prime_squarefree.mp h.1 5 (by norm_num) (by norm_num)
theorem PF14 : ¬ (Pfr 3 (-2) (6 : ℝ) 7) := by
  intro h
  have := h.2.2 7 (by rw [pf7]; simp)
  norm_num at this
theorem PF15 : Pfr 3 (-2) (5 : ℝ) 5 := Pfr_p (by norm_num) (by decide) (by norm_num)
theorem PF16 : ¬ (Pfr 3 (-2) (9/2 : ℝ) 5) := by
  intro h
  have := h.2.2 5 (by rw [pf5]; simp)
  norm_num at this
theorem PF17 : Pfr 3 (-2) (7 : ℝ) 35 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [show (35 : ℕ) = 5 * 7 by rfl]
    exact (Nat.squarefree_mul (by norm_num)).2
      ⟨(show Nat.Prime 5 by norm_num).squarefree, (show Nat.Prime 7 by norm_num).squarefree⟩
  · rw [pf35]; intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
theorem PF18 : Pfr 3 (-2) (6 : ℝ) 1 := Pfr_one _ _ _
theorem PF19 : ¬ (Pfr 3 (-2) (6 : ℝ) 0) := Pfr_zero _ _ _
theorem PF20 : Pfr 3 (-2) (-1 : ℝ) 1 := Pfr_one _ _ _
theorem PF21 : ¬ (Pfr 3 (-2) (6 : ℝ) 6) := by
  intro h; have := h.2.1; revert this; decide

theorem CU22 : cU (2 : ℝ) 12 = Real.log 2 + Real.log 3 := by
  rw [cU, d12]
  norm_num [Finset.sum_insert, vm1, vm2, vm3, vm4, vm6, vm12]
  ring
theorem CU23 : cU (5/2 : ℝ) 3 = Real.log 3 := by
  rw [cU, d3]; norm_num [Finset.sum_insert, vm1, vm3]
theorem CU24 : cU (3 : ℝ) 3 = 0 := by
  rw [cU, d3]; norm_num [Finset.sum_insert, vm1, vm3]
theorem CU25 : cU (2 : ℝ) 5 = Real.log 5 := by
  rw [cU, d5]; norm_num [Finset.sum_insert, vm1, vm5]
theorem CU26 : cU (-1 : ℝ) 0 = 0 := by simp [cU]
theorem CU27 : cU (-1 : ℝ) 1 = 0 := by simp [cU]
theorem CU28 : cU (0 : ℝ) 1 = 0 := by simp [cU]
theorem CU29 : cU (0 : ℝ) 4 = 2*Real.log 2 := by
  rw [cU, d4]; norm_num [Finset.sum_insert, vm1, vm2, vm4]; ring

theorem PP30 : pp (1 : ℝ) 1 0 = 0 := by simp [pp]
theorem PP31 : pp (1 : ℝ) 1 1 = 0 := by simp [pp]
theorem PP32 : pp (1 : ℝ) 1 2 = (Real.log 2) := by
  rw [pp, Zc_one, RZe 2 (by norm_num)]; norm_num [vm2]
theorem PP33 : pp (1 : ℝ) 1 3 = 0 := by
  rw [pp, Zc_one, RZe 3 (by norm_num)]; norm_num
theorem PP34 : pp (1 : ℝ) 1 4 = (Real.log 2) := by
  rw [pp, Zc_one, RZe 4 (by norm_num)]; norm_num [vm4]
theorem PP35 : pp (1 : ℝ) 1 6 = 0 := by
  rw [pp, vm6]; ring
theorem PP36 : pp (1 : ℝ) 0 2 = 0 := by
  rw [pp, show Rough.Zc 1 0 = 1 by simp [Rough.Zc], RZ_small (by norm_num)]; ring

end Pins1093

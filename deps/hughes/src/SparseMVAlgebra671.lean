import MvPlan

namespace SparseMV671
open Finset Complex ArcsMV

/-- Translate the prime phases; primality supplies the nonzero bases. -/
theorem shifted_power (P u t : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j : ℕ)
    (hprime : ∀ p ∈ Pset, p.Prime) :
    Ps P Pset v (t + u) ^ j = ((P : ℂ)⁻¹) ^ j *
      (∑ p ∈ Pset, (v p * (p : ℂ) ^ ((u : ℂ) * I)) *
        (p : ℂ) ^ ((t : ℂ) * I)) ^ j := by
  unfold Ps
  rw [mul_pow]
  congr 2
  refine sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  rw [ofReal_add, add_mul, cpow_add _ _ hp0]
  ring

/-- Scaling both the polynomial and its coefficient energy. -/
theorem normalized_coefficients (hCoef : ArcsMVPlan.Coef)
    (P u : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ)
    (hP : 0 < P) (hprime : ∀ p ∈ Pset, p.Prime)
    (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (hN : 1 ≤ N)
    (hsize : ∀ p ∈ Pset, p ^ j ≤ N) :
    ∃ a : ℕ → ℂ, (∀ t : ℝ, Ps P Pset v (t + u) ^ j = dpoly N a t) ∧
      ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤
        (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) := by
  let w : ℕ → ℂ := fun p => v p * (p : ℂ) ^ ((u : ℂ) * I)
  have hw : ∀ p ∈ Pset, ‖w p‖ ≤ 1 := by
    intro p hp
    dsimp [w]
    rw [norm_mul, norm_natCast_cpow_of_pos (hprime p hp).pos]
    simpa using hv p hp
  obtain ⟨c, hc, hE⟩ := hCoef Pset w j N hprime hw hN hsize
  let q : ℂ := ((P : ℂ)⁻¹) ^ j
  refine ⟨fun n => q * c n, ?_, ?_⟩
  · intro t
    rw [shifted_power P u t Pset v j hprime]
    change q * (∑ p ∈ Pset, w p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = _
    rw [hc]
    simp only [dpoly, mul_sum, mul_assoc]
  · have hq : ‖q‖ ^ 2 = (P ^ (2 * j))⁻¹ := by
      dsimp [q]
      rw [norm_pow, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hP]
      rw [← pow_mul, mul_comm j 2, inv_pow]
    calc
      ∑ n ∈ Icc 1 N, ‖q * c n‖ ^ 2 =
          ‖q‖ ^ 2 * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
            simp only [norm_mul, mul_pow, mul_sum]
      _ ≤ ‖q‖ ^ 2 * ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left hE (sq_nonneg _)
      _ = (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) := by
        rw [hq, div_eq_mul_inv, mul_comm]

/-- A non-strict estimate deliberately includes the zeroth power. -/
theorem witness_energy (η : ℝ) (z : ℂ) (j : ℕ) (hη : 0 ≤ η) (hz : η ≤ ‖z‖) :
    η ^ (2 * j) ≤ ‖z ^ j‖ ^ 2 := by
  rw [norm_pow, ← pow_mul, mul_comm j 2]
  exact pow_le_pow_left₀ hη hz _

end SparseMV671

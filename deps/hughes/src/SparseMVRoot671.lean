import SparseMVAlgebra671
import SparseMVPoints671

namespace SparseMV671
open Finset ArcsMV

/-- SparseMV (lines 1111-1115), with exactly MVpts and Coef as inputs. -/
theorem main (hMV : MVpts) (hCoef : ArcsMVPlan.Coef) : ArcsMVPlan.SparseMV := by
  classical
  intro P u Y η Pset v j N S hP hY hη hprime hv hN hsize hS
  obtain ⟨a, ha, hE⟩ := normalized_coefficients hCoef P u Pset v j N hP hprime hv hN hsize
  have hex : ∀ n : ℤ, ∃ t : ℝ, n ∈ S →
      (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y ∧ η < ‖Ps P Pset v (t + u)‖ := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨t, ht⟩ := hS n hn
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose τ hτ using hex
  have hlow : (S.card : ℝ) * η ^ (2 * j) ≤ ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 := by
    calc
      (S.card : ℝ) * η ^ (2 * j) = ∑ _n ∈ S, η ^ (2 * j) := by simp
      _ ≤ ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 := by
        apply sum_le_sum
        intro n hn
        rw [← ha]
        exact witness_energy η _ j hη.le (hτ n hn).2.2.2.le
  have hupper := all_points_bound hMV N a Y hY S τ
    (fun n hn => ⟨(hτ n hn).1, (hτ n hn).2.1, (hτ n hn).2.2.1⟩)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hfactor : 0 ≤ 2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
      (1 + 2 * Real.log (N : ℝ))) := by positivity
  exact hlow.trans (hupper.trans (mul_le_mul_of_nonneg_left hE hfactor))

end SparseMV671

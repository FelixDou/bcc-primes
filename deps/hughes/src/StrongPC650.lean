import HeadPlan602
import Audit626Shapes

/-!
# StrongPairCount (n79; the paper line 887) from the closed PairCount (n70)

unit, fresh namespace `StrongPC650`. For `0 ≤ Y` this is `PairCount`. For `Y < 0` both filters are
empty (`aval` is a natural number, `4 Y < 0`), so both left sides are `0`, and both right sides are
nonnegative because `V_i = ∑_{p ∈ P_i} 1/p ≥ 0`.
-/

namespace StrongPC650

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

theorem Vb_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  unfold Vb
  exact Finset.sum_nonneg (fun p _ => by positivity)

theorem main (hPC : EngineHeadPlan.PairCount) : Audit626Shapes.StrongPairCount := by
  intro X Y
  by_cases hY : 0 ≤ Y
  · exact hPC X Y hY
  · have hY' : Y < 0 := not_le.mp hY
    have hno : ∀ ab : Tup X × Tup X, ¬ ((aval ab.1 : ℝ) ≤ 4 * Y) := by
      intro ab h
      have h0 : (0 : ℝ) ≤ (aval ab.1 : ℝ) := Nat.cast_nonneg _
      linarith
    classical
    have h1 : (Finset.univ.filter (fun ab : Tup X × Tup X =>
        (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro ab _ h
      exact hno ab h.1
    have h2 : (Finset.univ.filter (fun ab : Tup X × Tup X =>
        ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
        (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro ab _ h
      exact hno ab h.2.1
    have hS : 0 ≤ ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
        (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j) := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      apply Finset.sum_nonneg; intro p _
      have := Vb_nonneg X i
      have := Vb_nonneg X j
      positivity
    refine ⟨?_, ?_⟩
    · convert (show (0 : ℝ) ≤ 16 * Y ^ 2 by positivity) using 1
      convert mul_zero ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ using 2
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      convert h1
    · convert (show (0 : ℝ) ≤ 16 * Y ^ 2 * ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
          (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j) by positivity) using 1
      convert mul_zero ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ using 2
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      convert h2

end StrongPC650

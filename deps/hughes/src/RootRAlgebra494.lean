import RootDecompDefs479
import RootEdges461
import RootPathBound479
import RootArithPath479
import RootPathClassMap479
import RootModelIntegral479
import RootSlabEstimate479
import RootPathMass479
import RootImZero479
import RootHypFacts479
import RootParam479

namespace RootR494
open Reg Count Dirty Engine EngineRoot RootDecomp479
open scoped BigOperators

lemma scalar_error {ι : Type*} (s : Finset ι) (f : ι → ℂ) (n m : ι → ℝ)
    (z : ℂ) (c a e mass : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hz : z.im = 0) (hre : z.re = c * ∑ i ∈ s, (f i).re * n i)
    (herr : ∀ i ∈ s, |n i - m i| ≤ a * e)
    (hmass : c * ∑ i ∈ s, ‖f i‖ ≤ mass) :
    ‖z - ((c * ∑ i ∈ s, (f i).re * m i : ℝ) : ℂ)‖ ≤ a * (mass * e) := by
  have hz' : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hz]
  have hid : z.re - c * ∑ i ∈ s, (f i).re * m i =
      c * ∑ i ∈ s, (f i).re * (n i - m i) := by
    rw [hre, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    ‖z - ((c * ∑ i ∈ s, (f i).re * m i : ℝ) : ℂ)‖
        = |z.re - c * ∑ i ∈ s, (f i).re * m i| := by
          conv_lhs => rw [hz']
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = c * |∑ i ∈ s, (f i).re * (n i - m i)| := by
      rw [hid, abs_mul, abs_of_nonneg hc]
    _ ≤ c * ∑ i ∈ s, |(f i).re * (n i - m i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
    _ ≤ c * ∑ i ∈ s, ‖f i‖ * (a * e) := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_re_le_norm _) (herr i hi) (abs_nonneg _) (norm_nonneg _)
    _ = (c * ∑ i ∈ s, ‖f i‖) * (a * e) := by rw [← Finset.sum_mul]; ring
    _ ≤ mass * (a * e) := mul_le_mul_of_nonneg_right hmass (mul_nonneg ha he)
    _ = a * (mass * e) := by ring

lemma slabErr_nonneg (C0 A B S T : ℝ) (M NB : ℕ) (ν : ℤ)
    (hC : 0 ≤ C0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    0 ≤ slabErr C0 A B S T M NB ν := by
  unfold slabErr
  positivity

end RootR494

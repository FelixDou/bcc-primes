import ClassErrorTools984
noncomputable section
open Classical Finset Dirty EngineEnd ArcsAL CofTypeI959 CofTypeICoarse959 CofTypeIAssembly972
namespace CofClassSum984

theorem bound (hLoss : ClassLoss) (x A : ℝ) (fa : ℕ) (ν : ℤ)
    (hA : 0 < A) (hL : 1 ≤ Real.log x) (F : ℕ → ℕ → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hF : ∀ u ∈ smallParts x A fa ν, ∀ c ∈ units fa u, ‖F u c‖ ≤ E) :
    ‖∑ u ∈ smallParts x A fa ν, (TypeI.tau 4 u : ℂ)*∑ c ∈ units fa u, F u c‖ ≤
      E*((fa : ℝ)*(2*A+11)^3*Real.log x^(4*A+23)) := by
  have hcount : (∑ u ∈ smallParts x A fa ν, (TypeI.tau 4 u : ℝ)*(fa*u).totient) ≤
      (fa : ℝ)*(2*A+11)^3*Real.log x^(4*A+23) := by
    apply le_trans _ (hLoss fa A (Real.log x) hA hL)
    apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset _ _
    · intro u _ _; positivity
  calc
    _ ≤ ∑ u ∈ smallParts x A fa ν, ‖(TypeI.tau 4 u : ℂ)*∑ c ∈ units fa u, F u c‖ := norm_sum_le _ _
    _ = ∑ u ∈ smallParts x A fa ν, (TypeI.tau 4 u : ℝ)*‖∑ c ∈ units fa u, F u c‖ := by
      apply sum_congr rfl; intro u _; rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ u ∈ smallParts x A fa ν, (TypeI.tau 4 u : ℝ)*((units fa u).card*E) := by
      apply sum_le_sum; intro u hu
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ c ∈ units fa u, ‖F u c‖ := norm_sum_le _ _
        _ ≤ ∑ c ∈ units fa u, E := sum_le_sum (fun c hc => hF u hu c hc)
        _ = _ := by simp
    _ = E*∑ u ∈ smallParts x A fa ν, (TypeI.tau 4 u : ℝ)*(fa*u).totient := by
      rw [mul_sum]
      apply sum_congr rfl; intro u _
      rw [CofClassError984.unit_card]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount hE

end CofClassSum984

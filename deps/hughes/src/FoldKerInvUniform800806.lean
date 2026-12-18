import FoldKerInvPureMoments800806

open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806

/-- The closed obligation n48, using the exact unchanged definition from n52. -/
theorem uniformMoments : FoldKer792806.UniformMoments := by
  intro ψ hψ hcψ
  obtain ⟨R,hR,hψ0⟩ := compact_support_radius hcψ
  choose C hC hbounds using (fun n : ℕ => pure_slice_bounds ψ hψ hψ0 n)
  let W : ℝ := (2*π)⁻¹*(2*π)⁻¹*(Real.log 32-Real.log (1/2))*(4*R)
  refine ⟨fun n => max (W*C 0) (W*C n), ?_⟩
  intro Λ X lam hΛ hX hlam
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  let K := kernel (cutoffBump : ℝ → ℝ) ψ X lam
  have hKs : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K) :=
    kernel_smooth _ ψ cutoff_smooth hψ X lam
  have hKc : HasCompactSupport (Function.uncurry K) :=
    kernel_hasCompactSupport _ ψ cutoff_zero hXp hψ0
  have hab : Real.log (1/2) ≤ Real.log 32 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hcd : -(2*R) ≤ 2*R := by linarith
  have hz : ∀ z q : ℝ, z ∉ Icc (Real.log (1/2)) (Real.log 32) → K z q = 0 := by
    intro z q h
    by_contra hn
    obtain ⟨hl,hu,_⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn
    exact h ⟨hl,hu⟩
  have hq : ∀ z q : ℝ, q ∉ Icc (-(2*R)) (2*R) → K z q = 0 := by
    intro z q h
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn).2.2
    exact h (abs_le.mp hb)
  have hs_moment : ∀ (n : ℕ) (v s : ℝ),
      |s|^n * ‖doubleAngular K v s‖ ≤ W*C n*Λ^n := by
    intro n v s
    have hh := doubleAngular_inner_moment K hab hcd hKs hz hq n
      (fun z q => (hbounds n Λ X lam hΛ hX hlam z q).1) v s
    calc
      _ ≤ (2*π)⁻¹*((2*π)⁻¹*(C n*Λ^n)*(Real.log 32-Real.log (1/2)))*
          (2*R-(-(2*R))) := hh
      _ = W*C n*Λ^n := by dsimp [W]; ring
  have hv_moment : ∀ (n : ℕ) (v s : ℝ),
      |v|^n * ‖doubleAngular K v s‖ ≤ W*C n*Λ^n := by
    intro n v s
    rw [doubleAngular_swap K hKs.continuous hKc v s]
    have hswap : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun q z => K z q)) := by
      change ContDiff ℝ (⊤ : ℕ∞) ((Function.uncurry K) ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ))
      exact hKs.comp (contDiff_snd.prodMk contDiff_fst)
    have hh := doubleAngular_inner_moment (fun q z => K z q) hcd hab hswap
      (fun q z h => hq z q h) (fun q z h => hz z q h) n
      (fun q z => (hbounds n Λ X lam hΛ hX hlam z q).2) s v
    calc
      _ ≤ (2*π)⁻¹*((2*π)⁻¹*(C n*Λ^n)*(2*R-(-(2*R))))*
          (Real.log 32-Real.log (1/2)) := hh
      _ = W*C n*Λ^n := by dsimp [W]; ring
  dsimp only
  intro n v s
  have h0 : ‖doubleAngular K v s‖ ≤ W*C 0 := by
    simpa only [pow_zero, one_mul, mul_one] using hs_moment 0 v s
  have normalized : ∀ a : ℝ, |a|^n*‖doubleAngular K v s‖ ≤ W*C n*Λ^n →
      (|a|/Λ)^n*‖doubleAngular K v s‖ ≤ max (W*C 0) (W*C n) := by
    intro a ha
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hΛp n)]
    exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hΛp.le n))
  exact ⟨h0.trans (le_max_left _ _), normalized v (hv_moment n v s),
    normalized s (hs_moment n v s)⟩

/-- Unconditional local proof of the top-level audit's unchanged KerInv statement. -/
theorem kerInv : ArcsFold.ArcsMJ.KerInv := FoldKer792806.kerInv_of_uniformMoments uniformMoments

end FoldKer800806

import FoldKerInvTransfer800806

open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806

theorem tsupport_iterated_subset (f : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem iterated_zero_outside {f : ℝ → ℂ} {S : Set ℝ} (hS : IsClosed S)
    (hf : ∀ x, x ∉ S → f x = 0) (n : ℕ) {x : ℝ} (hx : x ∉ S) :
    iteratedDeriv n f x = 0 := by
  by_contra hn
  have hts : tsupport f ⊆ S := closure_minimal
    (fun y hy => by by_contra h; exact hy (hf y h)) hS
  exact hx (hts (tsupport_iterated_subset f n (subset_tsupport _ hn)))

theorem pure_slice_bounds (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hψ0 : ∀ u : ℝ, R < |u| → ψ u = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      ∀ z q : ℝ,
        ‖iteratedDeriv n (fun z => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) z‖ ≤ C*Λ^n ∧
        ‖iteratedDeriv n (fun q => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) q‖ ≤ C*Λ^n := by
  obtain ⟨C,hC,hbound⟩ := normalized_bounds (cutoffBump : ℝ → ℝ) ψ cutoff_smooth hψ R n
  refine ⟨C,hC,?_⟩
  intro Λ X lam hΛ hX hlam z q
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  have hz0 : ∀ z q : ℝ, z ∉ Icc (Real.log (1/2)) (Real.log 32) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hz
    by_contra hn
    obtain ⟨hl,hu,_⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn
    exact hz ⟨hl,hu⟩
  have hq0 : ∀ z q : ℝ, q ∉ Icc (-(2*R)) (2*R) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hq
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn).2.2
    exact hq (abs_le.mp hb)
  by_cases hz : z ∈ Icc (Real.log (1/2)) (Real.log 32)
  · by_cases hq : q ∈ Icc (-(2*R)) (2*R)
    · have he : X⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hXp.le, inv_le_one_of_one_le₀ hX⟩
      have hd : Λ⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hΛp.le, inv_le_one_of_one_le₀ hΛ⟩
      have ht : lam*Λ⁻¹ ∈ Icc (-1 : ℝ) 1 := by
        have hh : |lam*Λ⁻¹| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΛp)]
          calc
            |lam| * Λ⁻¹ ≤ Λ*Λ⁻¹ := mul_le_mul_of_nonneg_right hlam (inv_nonneg.mpr hΛp.le)
            _ = 1 := mul_inv_cancel₀ hΛp.ne'
        exact abs_le.mp hh
      obtain ⟨hbz,hbq⟩ := hbound (z,q,X⁻¹,lam*Λ⁻¹,Λ⁻¹) hz hq he ht hd
      rw [normalizedZ_derivative_norm _ ψ cutoff_smooth hψ hXp.ne' n] at hbz
      rw [normalizedQ_derivative_norm _ ψ cutoff_smooth hψ hXp.ne' n] at hbq
      have transfer : ∀ a : ℝ, |Λ⁻¹|^n*a ≤ C → a ≤ C*Λ^n := by
        intro a ha
        rw [abs_of_pos (inv_pos.mpr hΛp), inv_pow] at ha
        calc
          a = (Λ^n) * ((Λ^n)⁻¹*a) := by field_simp
          _ ≤ (Λ^n)*C := mul_le_mul_of_nonneg_left ha (by positivity)
          _ = _ := by ring
      exact ⟨transfer _ hbz, transfer _ hbq⟩
    · have hzero : (fun z => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) = 0 :=
        funext (fun z => hq0 z q hq)
      have hqzero := iterated_zero_outside isClosed_Icc (hq0 z) n hq
      rw [hzero, iteratedDeriv_const_zero, hqzero, norm_zero]
      exact ⟨by positivity, by positivity⟩
  · have hzero : (fun q => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) = 0 :=
      funext (fun q => hz0 z q hz)
    have hzzero := iterated_zero_outside isClosed_Icc (fun z hz => hz0 z q hz) n hz
    rw [hzero, iteratedDeriv_const_zero, hzzero, norm_zero]
    exact ⟨by positivity, by positivity⟩

end FoldKer800806

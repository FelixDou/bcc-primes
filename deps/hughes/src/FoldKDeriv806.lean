import FoldKerMixedTransfer806

open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806

theorem mixed_bounds (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hψ0 : ∀ u : ℝ, R < |u| → ψ u = 0) (j1 j2 : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      ∀ z q : ℝ, ‖iteratedDeriv j1 (fun z' =>
        iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) z‖ ≤ C*Λ^(j1+j2) := by
  obtain ⟨C,hC,hbound⟩ := normalized_bound (cutoffBump : ℝ → ℝ) ψ cutoff_smooth hψ R j1 j2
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
      have hb := hbound (z,q,X⁻¹,lam*Λ⁻¹,Λ⁻¹) hz hq he ht hd
      rw [normalized_mixed_norm _ ψ cutoff_smooth hψ hXp.ne' j1 j2] at hb
      rw [abs_of_pos (inv_pos.mpr hΛp), inv_pow] at hb
      calc
        _ = (Λ^(j1+j2)) * ((Λ^(j1+j2))⁻¹ * ‖iteratedDeriv j1 (fun z' =>
          iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) z‖) := by field_simp
        _ ≤ (Λ^(j1+j2))*C := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    · have hzero : (fun z' => iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) = 0 := by
        funext z'
        exact iterated_zero_outside isClosed_Icc (hq0 z') j2 hq
      rw [hzero, iteratedDeriv_const_zero, norm_zero]
      positivity
  · have hinner : ∀ z', z' ∉ Icc (Real.log (1/2)) (Real.log 32) →
        iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q = 0 := by
      intro z' hz'
      have he : kernel (cutoffBump : ℝ → ℝ) ψ X lam z' = 0 := funext (fun q' => hz0 z' q' hz')
      rw [he, iteratedDeriv_const_zero]
    rw [iterated_zero_outside isClosed_Icc hinner j1 hz, norm_zero]
    positivity

theorem kDeriv : ArcsFold.ArcsMJ.KDeriv := by
  intro ψ hψ hc
  obtain ⟨R,hR,hψ0⟩ := compact_support_radius hc
  have hb := fun j1 j2 => mixed_bounds ψ hψ hψ0 j1 j2
  choose D hD hbD using hb
  let Rbig : ℝ := max (max |Real.log (1/2)| |Real.log 32|) (2*R) + 1
  refine ⟨(cutoffBump : ℝ → ℝ),1,Rbig,D,cutoff_smooth,cutoff_compact,cutoff_zero,cutoff_one,
    le_rfl,?_,hD,?_⟩
  · dsimp [Rbig]
    have : 0 ≤ max (max |Real.log (1/2)| |Real.log 32|) (2*R) :=
      (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  · intro Λ X lam hΛ hX hlam
    change ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (kernel (cutoffBump : ℝ → ℝ) ψ X lam)) ∧ _
    refine ⟨kernel_smooth _ ψ cutoff_smooth hψ X lam,
      kernel_hasCompactSupport _ ψ cutoff_zero (by linarith) hψ0,?_,
      (fun j1 j2 z q => hbD j1 j2 Λ X lam hΛ hX hlam z q)⟩
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro p hp
    obtain ⟨hl,hu,hq⟩ := kernel_support_bound _ ψ cutoff_zero (by linarith : 0 < X) hψ0 hp
    have hzlo := (neg_abs_le (Real.log (1/2)))
    have hzhi := le_abs_self (Real.log 32)
    have hr1 : |Real.log (1/2)| ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_left |Real.log (1/2)| |Real.log 32|,
        le_max_left (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    have hr2 : |Real.log 32| ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_right |Real.log (1/2)| |Real.log 32|,
        le_max_left (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    have hr3 : 2*R ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_right (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    exact ⟨⟨by linarith,by linarith⟩,abs_le.mp (hq.trans hr3)⟩

end FoldKerMixed806

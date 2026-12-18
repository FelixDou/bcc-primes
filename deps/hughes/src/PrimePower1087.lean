import PrimeFinite1087
import PrimeAsympt1087

namespace PrimePower1087

-- The stronger result needs only kappa>0 and theta<1; all affine parameters are arbitrary.
theorem strengthened (κ θ A : ℝ) (K0 : ℕ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Dirty.Data), X.K = K0 → ∀ c Cflat : ℝ, Cof2Plan.BandHyp c θ Cflat x X →
      ∀ (ξ γ : ℕ → ℂ), (∀ p, ‖ξ p‖ ≤ 1) → (∀ h, ‖γ h‖ ≤ 1) →
      ∀ (fa : ℕ) (ν : ℤ),
        ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2Plan.pp x κ)‖ ≤ 2 * x * Real.log x ^ (-A) := by
  obtain ⟨x0, hx02, hbound⟩ := eventual_bound κ θ A (K0 : ℝ) hκ hθ
  refine ⟨x0, hx02, ?_⟩
  intro x hx X hX c Cflat hband ξ γ hξ hγ fa ν
  have hx1 : 1 ≤ x := by linarith
  have hb := finite_bound (κ := κ) hx1 hband ξ γ hξ hγ fa ν
  rw [hX] at hb
  exact hb.trans (hbound x hx)

theorem primePower : Cof2Plan.PrimePower := by
  intro c κ θ A fa K0 hc hκ hθ hsum hA hfa Cflat hCflat ν hν
  have ht : θ < 1 := by linarith
  obtain ⟨x0, hx02, hbound⟩ := strengthened κ θ A K0 hκ ht
  refine ⟨2, x0, ?_⟩
  intro x hx X hX ξ γ hband hξ hγ
  exact hbound x hx X hX c Cflat hband ξ γ hξ hγ fa ν

end PrimePower1087

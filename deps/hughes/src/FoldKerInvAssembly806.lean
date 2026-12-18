import ArcsFoldTargets
import FoldKerInvCoordinates806
import FoldKerInvDecay806
import FoldKerInvTransform806
import FoldKerInvSupport806

open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

/-- The remaining uniform Fourier estimate. Every constant is outside Λ,X,lam.
The frequency coordinates are divided by Λ before raising to a natural power.
This definition is not claimed proved in the local partial packet. -/
def UniformKernelData : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ (φ : ℝ → ℝ) (X0 : ℝ) (D : ℕ → ℝ),
      (∀ w : ℝ, 1 ≤ w → w ≤ 16 → φ w = 1) ∧ 1 ≤ X0 ∧
      ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
        let K := kernel φ ψ X lam
        SliceData K ∧ Continuous (Function.uncurry (doubleAngular K)) ∧
          ∀ (n : ℕ) (v s : ℝ),
            ‖doubleAngular K v s‖ ≤ D n ∧
            (|v| / Λ) ^ n * ‖doubleAngular K v s‖ ≤ D n ∧
            (|s| / Λ) ^ n * ‖doubleAngular K v s‖ ≤ D n

/-- A partial assembly, with the one still-open premise displayed as an argument.
The conclusion is the exact top-level audit's definition, imported without restatement. -/
theorem kerInv_of_uniformData (h : UniformKernelData) : ArcsFold.ArcsMJ.KerInv := by
  intro ψ hψ hc j
  obtain ⟨φ, X0, D, hφ, hX0, hdata⟩ := h ψ hψ hc
  refine ⟨3 * 4 ^ j * D (2 * j), X0, ?_⟩
  intro Λ X lam hΛ hX hlam
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  obtain ⟨hslice, hcont, hmom⟩ := hdata Λ X lam hΛ hX hlam
  let K := kernel φ ψ X lam
  let F := doubleAngular K
  have hdecay : ∀ (k : ℕ) (v s : ℝ), ‖F v s‖ ≤
      (3 * 4 ^ k * D (2 * k)) * (1 + |v| / Λ) ^ (-(k : ℝ)) *
        (1 + |s| / Λ) ^ (-(k : ℝ)) := by
    intro k v s
    obtain ⟨h0, hv, hs⟩ := hmom (2 * k) v s
    exact product_decay_of_pure (norm_nonneg _) (by positivity) (by positivity) k h0 hv hs
  refine ⟨F, hcont, hdecay j, ?_, ?_⟩
  · exact integrable_rescaled_of_decay F hcont hΛp hXp (hdecay 2)
  · intro w w' hw hw16 hw' hw'16
    apply kernel_inversion_frozen φ ψ F lam hXp (by linarith) (by linarith)
      (hφ w hw hw16) (hφ w' hw' hw'16)
    intro z q
    exact two_inversions K hslice.continuous_K hslice.integrable_K
      hslice.integrable_fourier_K hslice.continuous_A hslice.integrable_A
      hslice.integrable_fourier_A z q

/-- Sharper remaining gap: pure normalized Fourier moments for one fixed cutoff.
No regularity or L1 assumptions are included; those are discharged below.
Proving this Prop would complete the target through kerInv_of_uniformMoments. -/
def UniformMoments : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ D : ℕ → ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      let F := doubleAngular (kernel (cutoffBump : ℝ → ℝ) ψ X lam)
      ∀ (n : ℕ) (v s : ℝ),
        ‖F v s‖ ≤ D n ∧ (|v| / Λ) ^ n * ‖F v s‖ ≤ D n ∧
          (|s| / Λ) ^ n * ‖F v s‖ ≤ D n

theorem uniformData_of_moments (h : UniformMoments) : UniformKernelData := by
  intro ψ hψ hcψ
  obtain ⟨D, hD⟩ := h ψ hψ hcψ
  obtain ⟨R, hR, hψzero⟩ := compact_support_radius hcψ
  refine ⟨(cutoffBump : ℝ → ℝ), 1, D, cutoff_one, le_rfl, ?_⟩
  intro Λ X lam hΛ hX hlam
  have hXp : 0 < X := by linarith
  have hΛp : 0 < Λ := by linarith
  let K := kernel (cutoffBump : ℝ → ℝ) ψ X lam
  have hK : Continuous (Function.uncurry K) :=
    kernel_continuous _ ψ cutoff_smooth.continuous hψ.continuous X lam
  have hz : ∀ z q : ℝ, z ∉ Set.Icc (Real.log (1 / 2)) (Real.log 32) → K z q = 0 := by
    intro z q hz
    by_contra hn
    obtain ⟨hl, hu, _⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψzero hn
    exact hz ⟨hl, hu⟩
  have hq : ∀ z q : ℝ, q ∉ Set.Icc (-(2 * R)) (2 * R) → K z q = 0 := by
    intro z q hq
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψzero hn).2.2
    exact hq (abs_le.mp hb)
  have hKs : ContDiff ℝ 2 (Function.uncurry K) :=
    (kernel_smooth _ ψ cutoff_smooth hψ X lam).of_le (by simp)
  have hm : ∀ v s : ℝ, ‖doubleAngular K v s‖ ≤ D 2 ∧
      (|v| / Λ) ^ 2 * ‖doubleAngular K v s‖ ≤ D 2 := by
    intro v s
    exact ⟨(hD Λ X lam hΛ hX hlam 2 v s).1, (hD Λ X lam hΛ hX hlam 2 v s).2.1⟩
  obtain ⟨hslice, hF⟩ := sliceData_of_moments K hKs hz hq hΛp hm
  exact ⟨hslice, hF, hD Λ X lam hΛ hX hlam⟩

theorem kerInv_of_uniformMoments (h : UniformMoments) : ArcsFold.ArcsMJ.KerInv :=
  kerInv_of_uniformData (uniformData_of_moments h)


end FoldKer792806

import FoldKerInvFourier806
import FoldKerInvDecay806

open MeasureTheory Complex Real FourierTransform Set

namespace FoldKer792806

noncomputable def doubleAngular (K : ℝ → ℝ → ℂ) (v s : ℝ) : ℂ :=
  angular (fun q => angular (fun z => K z q) s) v

theorem continuous_angular_family (H : ℝ → ℝ → ℂ)
    (hH : Continuous (Function.uncurry H)) {a b : ℝ}
    (hzero : ∀ p x : ℝ, x ∉ Icc a b → H p x = 0) :
    Continuous (fun p : ℝ × ℝ => angular (H p.2) p.1) := by
  let f : (ℝ × ℝ) → ℝ → ℂ := fun p x =>
    H p.2 x * Complex.exp (-((p.1 : ℂ) * x * I))
  have hfc : Continuous (Function.uncurry f) := by
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.2 p.2) :=
      hH.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)) from by fun_prop)
    exact hc.mul (by fun_prop)
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hfc
    (isCompact_Icc : IsCompact (Icc a b))
  have he : (fun p : ℝ × ℝ => angular (H p.2) p.1) =
      fun p => (2 * π : ℂ)⁻¹ * ∫ x in Icc a b, f p x := by
    ext p
    rw [angular_eq]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [f, hzero p.2 x hx])).symm
  rw [he]
  exact continuous_const.mul hc

theorem partial_angular_zero (K : ℝ → ℝ → ℂ) {c d s q : ℝ}
    (hzero : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (hq : q ∉ Icc c d) :
    angular (fun z => K z q) s = 0 := by
  simp [angular_eq, hzero _ _ hq]

theorem continuous_partial_angular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b : ℝ}
    (hzero : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0) :
    Continuous (fun p : ℝ × ℝ => angular (fun z => K z p.2) p.1) := by
  exact continuous_angular_family (fun q z => K z q)
    (hK.comp continuous_swap) (fun q z hz => hzero z q hz)

theorem continuous_doubleAngular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b c d : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) :
    Continuous (Function.uncurry (doubleAngular K)) := by
  have hc := continuous_partial_angular K hK hz
  exact continuous_angular_family (fun s q => angular (fun z => K z q) s) hc
    (fun s q h => partial_angular_zero K hq h)

theorem integrable_partial_angular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b c d : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (s : ℝ) :
    Integrable (fun q => angular (fun z => K z q) s) := by
  have hc := (continuous_partial_angular K hK hz).comp
    ((continuous_const (y := s)).prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc c d))
  intro q h
  exact partial_angular_zero K hq h

theorem integrable_fourier_of_angular {f : ℝ → ℂ} (hf : Integrable (angular f)) :
    Integrable (𝓕 f) := by
  have hc : IsUnit (2 * π : ℂ)⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero (by
    exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)))
  have hi := (integrable_const_mul_iff hc (fun u : ℝ => 𝓕 f (u / (2 * π)))).mp hf
  exact (integrable_comp_div_iff (𝓕 f) (by positivity : (2 * π : ℝ) ≠ 0)).mp hi

structure SliceData (K : ℝ → ℝ → ℂ) : Prop where
  continuous_K : ∀ q, Continuous (fun z => K z q)
  integrable_K : ∀ q, Integrable (fun z => K z q)
  integrable_fourier_K : ∀ q, Integrable (𝓕 (fun z => K z q))
  continuous_A : ∀ s, Continuous (fun q => angular (fun z => K z q) s)
  integrable_A : ∀ s, Integrable (fun q => angular (fun z => K z q) s)
  integrable_fourier_A : ∀ s, Integrable (𝓕 (fun q => angular (fun z => K z q) s))

theorem sliceData_of_moments (K : ℝ → ℝ → ℂ)
    (hKs : ContDiff ℝ 2 (Function.uncurry K)) {a b c d Λ C : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (hΛ : 0 < Λ)
    (hm : ∀ v s : ℝ, ‖doubleAngular K v s‖ ≤ C ∧
      (|v| / Λ) ^ 2 * ‖doubleAngular K v s‖ ≤ C) :
    SliceData K ∧ Continuous (Function.uncurry (doubleAngular K)) := by
  have hK := hKs.continuous
  have hA := continuous_partial_angular K hK hz
  have hF := continuous_doubleAngular K hK hz hq
  have hcs : ∀ q : ℝ, HasCompactSupport (fun z => K z q) := by
    intro q
    exact HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc a b)) (fun z h => hz z q h)
  refine ⟨?_, hF⟩
  constructor
  · intro q
    exact hK.comp (continuous_id.prodMk (continuous_const (y := q)))
  · intro q
    exact (hK.comp (continuous_id.prodMk (continuous_const (y := q)))).integrable_of_hasCompactSupport
      (hcs q)
  · intro q
    exact integrable_fourier_C2 (hKs.comp (contDiff_id.prodMk (contDiff_const (c := q)))) (hcs q)
  · intro s
    have hp : Continuous (fun q : ℝ => (s, q)) := by fun_prop
    have hh := hA.comp hp
    exact hh
  · intro s
    exact integrable_partial_angular K hK hz hq s
  · intro s
    apply integrable_fourier_of_angular
    have hp : Continuous (fun v : ℝ => (v, s)) := by fun_prop
    have hh := hF.comp hp
    apply integrable_of_pure_square hh hΛ
    · intro v
      exact (hm v s).1
    · intro v
      exact (hm v s).2


end FoldKer792806

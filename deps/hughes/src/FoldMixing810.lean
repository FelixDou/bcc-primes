import Mathlib

open MeasureTheory Complex

namespace FoldMixing810

lemma weighted_cauchy {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {h f : α → ℝ} (hh : Integrable h ν) (hh0 : ∀ x, 0 ≤ h x)
    (hf : Integrable (fun x => h x * f x) ν)
    (hf2 : Integrable (fun x => h x * (f x) ^ 2) ν) :
    (∫ x, h x * f x ∂ν) ^ 2 ≤ (∫ x, h x ∂ν) * ∫ x, h x * (f x) ^ 2 ∂ν := by
  have hquad : ∀ z : ℝ, 0 ≤ (∫ x, h x ∂ν) * (z * z) +
      (-2 * ∫ x, h x * f x ∂ν) * z + ∫ x, h x * (f x) ^ 2 ∂ν := by
    intro z
    have hn : 0 ≤ ∫ x, h x * (z - f x) ^ 2 ∂ν :=
      integral_nonneg (fun x => mul_nonneg (hh0 x) (sq_nonneg _))
    have he : (fun x => h x * (z - f x) ^ 2) =
        fun x => h x * (z * z) + (h x * f x) * (-2 * z) + h x * (f x) ^ 2 := by
      funext x; ring
    have hi0 : Integrable (fun x => h x * (z * z)) ν := hh.mul_const _
    have hi1 : Integrable (fun x => (h x * f x) * (-2 * z)) ν := hf.mul_const _
    have his : Integrable (fun x => h x * (z * z) + (h x * f x) * (-2 * z)) ν := hi0.add hi1
    rw [he, integral_add his hf2, integral_add hi0 hi1, integral_mul_const,
      integral_mul_const] at hn
    nlinarith
  have hd := discrim_le_zero hquad
  dsimp [discrim] at hd
  nlinarith

lemma norm_integral_sq_le {g : ℝ → ℂ} (hg : Integrable g)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : ∀ u, ‖f u‖ ≤ 1) :
    ‖∫ u, g u * f u‖ ^ 2 ≤
      (∫ u, ‖g u‖) * ∫ u, ‖g u‖ * ‖f u‖ ^ 2 := by
  have hi1 : Integrable (fun u => ‖g u‖ * ‖f u‖) :=
    hg.norm.mul_bdd (c := 1) hf.norm.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => by
      simpa only [norm_norm] using hb u))
  have hi2 : Integrable (fun u => ‖g u‖ * ‖f u‖ ^ 2) :=
    hg.norm.mul_bdd (c := 1) (hf.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (f u), hb u]))
  have hnorm := norm_integral_le_integral_norm (μ := volume) (fun u => g u * f u)
  simp_rw [norm_mul] at hnorm
  have hsq : ‖∫ u, g u * f u‖ ^ 2 ≤ (∫ u, ‖g u‖ * ‖f u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact hsq.trans (weighted_cauchy hg.norm (fun u => norm_nonneg _) hi1 hi2)

lemma mixing_bound {ν : Measure ℝ} [SFinite ν] {g : ℝ → ℂ} (hg : Integrable g)
    {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hb : ∀ u t, ‖f u t‖ ≤ 1) {W : ℝ → ℝ} (hW : Integrable W ν)
    (hW0 : ∀ t, 0 ≤ W t) {R : ℝ}
    (hR : ∀ u, (∫ t, ‖f u t‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖∫ u, g u * f u t‖ ^ 2 * W t ∂ν) ≤ (∫ u, ‖g u‖) ^ 2 * R := by
  let H : ℝ × ℝ → ℝ := fun p => ‖g p.1‖ * (‖f p.1 p.2‖ ^ 2 * W p.2)
  have hprod : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * W p.2) (volume.prod ν) :=
    hg.norm.mul_prod hW
  have hHi : Integrable H (volume.prod ν) := by
    apply hprod.mono
    · exact hg.norm.aestronglyMeasurable.comp_fst.mul
        ((hf.norm.pow 2).aestronglyMeasurable.mul hW.aestronglyMeasurable.comp_snd)
    · apply Filter.Eventually.of_forall
      intro p
      dsimp [H]
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (hW0 p.2))),
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (hW0 p.2))]
      have hsq : ‖f p.1 p.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f p.1 p.2), hb p.1 p.2]
      nlinarith [mul_nonneg (norm_nonneg (g p.1)) (hW0 p.2),
        mul_nonneg (mul_nonneg (norm_nonneg (g p.1)) (hW0 p.2)) (show 0 ≤ 1 - ‖f p.1 p.2‖ ^ 2 by linarith)]
  have hi : Integrable (fun t => ∫ u, H (u,t)) ν := hHi.integral_prod_right
  have hpoint : ∀ t, ‖∫ u, g u * f u t‖ ^ 2 * W t ≤ (∫ u, ‖g u‖) * ∫ u, H (u,t) := by
    intro t
    have hft : Continuous (fun u => f u t) := hf.comp (continuous_id.prodMk continuous_const)
    have hs := mul_le_mul_of_nonneg_right (norm_integral_sq_le hg hft (fun u => hb u t)) (hW0 t)
    have he : (∫ u, H (u,t)) = (∫ u, ‖g u‖ * ‖f u t‖ ^ 2) * W t := by
      simp only [H, ← mul_assoc]
      exact integral_mul_const _ _
    rw [he]
    nlinarith
  have hleft0 : ∀ᵐ t ∂ν, 0 ≤ ‖∫ u, g u * f u t‖ ^ 2 * W t :=
    Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW0 t))
  calc
    _ ≤ ∫ t, (∫ u, ‖g u‖) * (∫ u, H (u,t)) ∂ν :=
      integral_mono_of_nonneg hleft0
        (hi.const_mul _) (Filter.Eventually.of_forall hpoint)
    _ = (∫ u, ‖g u‖) * ∫ u, ∫ t, H (u,t) ∂ν := by
      rw [integral_const_mul]
      congr 1
      exact (integral_integral_swap (μ := volume) (ν := ν)
        (f := fun u t => H (u,t)) hHi).symm
    _ ≤ (∫ u, ‖g u‖) ^ 2 * R := by
      have he : ∀ u, (∫ t, H (u,t) ∂ν) = ‖g u‖ * ∫ t, ‖f u t‖ ^ 2 * W t ∂ν := by
        intro u
        exact integral_const_mul (μ := ν) ‖g u‖ (fun t => ‖f u t‖ ^ 2 * W t)
      have hn : 0 ≤ ∫ u, ‖g u‖ := integral_nonneg (fun u => norm_nonneg _)
      have hle : (∫ u, ∫ t, H (u,t) ∂ν) ≤ (∫ u, ‖g u‖) * R := by
        rw [← integral_mul_const]
        apply integral_mono hHi.integral_prod_left (hg.norm.mul_const R)
        intro u
        change (∫ t, H (u,t) ∂ν) ≤ ‖g u‖ * R
        rw [he]
        exact mul_le_mul_of_nonneg_left (hR u) (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hle hn]


lemma finite_sum_bound {ι : Type*} (J : Finset ι) {ν : Measure ℝ}
    {F : ι → ℝ → ℂ} {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t)
    (hi : ∀ n ∈ J, Integrable (fun t => ‖F n t‖ ^ 2 * W t) ν)
    {R : ℝ} (hR : ∀ n ∈ J, (∫ t, ‖F n t‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖∑ n ∈ J, F n t‖ ^ 2 * W t ∂ν) ≤ (J.card : ℝ) ^ 2 * R := by
  classical
  have hp : ∀ t, ‖∑ n ∈ J, F n t‖ ^ 2 * W t ≤
      (J.card : ℝ) * ∑ n ∈ J, ‖F n t‖ ^ 2 * W t := by
    intro t
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J (fun n => F n t)) 2
    have hsq := hnorm.trans (sq_sum_le_card_mul_sum_sq (s := J) (f := fun n => ‖F n t‖))
    have := mul_le_mul_of_nonneg_right hsq (hW t)
    simpa only [Finset.sum_mul, mul_assoc] using this
  calc
    _ ≤ ∫ t, (J.card : ℝ) * ∑ n ∈ J, ‖F n t‖ ^ 2 * W t ∂ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW t)))
        ((integrable_finsetSum J hi).const_mul _) (Filter.Eventually.of_forall hp)
    _ = (J.card : ℝ) * ∑ n ∈ J, ∫ t, ‖F n t‖ ^ 2 * W t ∂ν := by
      rw [integral_const_mul, integral_finsetSum J hi]
    _ ≤ (J.card : ℝ) ^ 2 * R := by
      have hh := Finset.sum_le_sum hR
      simp only [Finset.sum_const, nsmul_eq_mul] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (J.card : ℝ) by positivity)]


end FoldMixing810

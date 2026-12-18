import FoldFactorAlgebra810

open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd

namespace FoldProof810

lemma normalized_product {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val)) (t : ℝ) :
    (∏ i : Fin X.K, ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
      ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ *
        ∑ b : Tup X, sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ) := by
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Complex.ofReal_prod,
    tuple_factor_sum ρ hinj t]

lemma mellin_shift {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) (t u : ℝ) :
    (Y : ℂ) ^ (-((u : ℂ) * I)) * (a : ℂ) ^ (((t + u : ℝ) : ℂ) * I) =
      (a : ℂ) ^ ((t : ℂ) * I) * ((a / Y : ℝ) : ℂ) ^ ((u : ℂ) * I) := by
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.ofReal_add, add_mul, Complex.cpow_add _ _ hac, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg ha.le hY.le, Complex.cpow_neg]
  ring

lemma bl_integrand_expand {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val))
    {Y : ℝ} (hY : 0 < Y) (gh : ℝ → ℂ) (t u : ℝ) :
    gh u * (Y : ℂ) ^ (-((u : ℂ) * I)) *
      (∏ i : Fin X.K, ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
        ρ p * (p : ℂ) ^ (((t + u : ℝ) : ℂ) * I) / (p : ℂ)) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ∑ b : Tup X,
        (gh u * (((aval b : ℝ) / Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) *
          (sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ)) := by
  rw [normalized_product ρ hinj]
  rw [mul_left_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have ha : 0 < (aval b : ℝ) := by exact_mod_cast tuple_pos b
  have hs := mellin_shift ha hY t u
  push_cast at hs ⊢
  linear_combination (∏ i : Fin X.K, (Vb X i : ℂ))⁻¹ * gh u * sig ρ (aval b) / (aval b : ℂ) * hs

theorem blFactor : ArcsFold.ArcsMJ.BlFactor := by
  classical
  intro K0 hK0 c κ Cflat cY L X hX k hc hCf hL hB η0 μ ρ gh hρ hgh hInv
  dsimp only
  refine ⟨normalized_band_norm ρ hρ, ?_⟩
  intro t
  have hY : 0 < k.Y := lt_of_lt_of_le (by norm_num) hB.2.2.2.2.1
  have hinj := tuple_injective hc hCf hL hB
  have ha : ∀ b : Tup X, 0 < (aval b : ℝ) := fun b => by exact_mod_cast tuple_pos b
  have hi : ∀ b : Tup X, Integrable (fun u : ℝ =>
      (gh u * (((aval b : ℝ) / k.Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) *
        (sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ))) := by
    intro b
    exact ((hInv _ (div_pos (ha b) hY)).1).mul_const _
  have heq := bl_integrand_expand ρ hinj hY gh t
  constructor
  · simp_rw [heq]
    exact (integrable_finset_sum _ (fun b _ => hi b)).const_mul _
  · simp_rw [heq]
    rw [integral_const_mul, integral_finset_sum _ (fun b _ => hi b)]
    simp_rw [integral_mul_const]
    have hv : ∀ b : Tup X,
        (∫ u : ℝ, gh u * (((aval b : ℝ) / k.Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) =
        ((aval b : ℝ) / k.Y * η0 ((aval b : ℝ) / k.Y) : ℝ) *
          Complex.exp (2 * Real.pi * I * ((μ * ((aval b : ℝ) / k.Y) : ℝ) : ℂ)) := by
      intro b
      exact (hInv _ (div_pos (ha b) hY)).2.symm
    simp_rw [hv]
    rw [ArcsFold.ArcsMJ.Bl, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hac : (aval b : ℂ) ≠ 0 := by exact_mod_cast (tuple_pos b).ne'
    have hYc : (k.Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    push_cast
    simp only [mul_div_assoc]
    field_simp


end FoldProof810

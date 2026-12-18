import RegBound

/-!
# C1 proof, generic layer: integral passage and the Frobenius bound

Over the frozen `RegDefs.lean` (`Reg.IsBound`, `Reg.normSq`) and Core's `RegBound.lean`.

* `isBound_of_bilinear`: `‖y* A x‖ ≤ c ‖x‖ ‖y‖` for all `x, y` and `0 ≤ c` give `IsBound A c`.
* `isBound_integral`: for any measure `μ` on `ℝ`, an integrable `g`, a matrix family `M v` with
 a.e.-strongly measurable entries of modulus `≤ 1`, and `IsBound (M v) β` for `μ`-a.e. `v`,
 the entrywise integral `∫ g v * M v k l ∂μ` is bounded by `β * ∫ ‖g‖ ∂μ`.
* `isBound_entry_le_one`: entries of modulus `≤ 1` give the bound `√(#rows · #cols)`.
-/

namespace C1P332

open MeasureTheory Matrix Reg

theorem isBound_of_bilinear {m k : Type} [Fintype m] [Fintype k] (A : Matrix m k ℂ) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ (x : k → ℂ) (y : m → ℂ), ‖star y ⬝ᵥ (A *ᵥ x)‖ ≤
      c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ m)‖) :
    IsBound A c := by
  rw [isBound_iff _ _ hc]
  intro x
  have h1 := h x (A *ᵥ x)
  rw [star_dot_self, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg' _), normSq_eq] at h1
  by_cases hy : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ = 0
  · rw [hy]
    exact mul_nonneg hc (norm_nonneg _)
  · have hpos : 0 < ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    have h3 : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ *
        ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
        (c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖) *
          ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ := by
      rw [← sq]
      exact h1
    exact le_of_mul_le_mul_right h3 hpos

theorem isBound_integral {R : Type} [Fintype R] {μ : Measure ℝ} (g : ℝ → ℂ)
    (hg : Integrable g μ) (M : ℝ → Matrix R R ℂ)
    (hMm : ∀ k l, AEStronglyMeasurable (fun v => M v k l) μ)
    (hM1 : ∀ v k l, ‖M v k l‖ ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hMb : ∀ᵐ v ∂μ, IsBound (M v) β) :
    IsBound (fun k l => ∫ v, g v * M v k l ∂μ) (β * ∫ v, ‖g v‖ ∂μ) := by
  have hint : ∀ k l, Integrable (fun v => g v * M v k l) μ := fun k l =>
    hg.mul_bdd (hMm k l) (Filter.Eventually.of_forall (fun v => hM1 v k l))
  apply isBound_of_bilinear _ (mul_nonneg hβ (integral_nonneg (fun v => norm_nonneg _)))
  intro x y
  have hid : star y ⬝ᵥ ((fun k l => ∫ v, g v * M v k l ∂μ : Matrix R R ℂ) *ᵥ x) =
      ∫ v, g v * (star y ⬝ᵥ (M v *ᵥ x)) ∂μ := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    have hfun : (fun v => g v * ∑ k, star (y k) * ∑ l, M v k l * x l) =
        fun v => ∑ k, ∑ l, (star (y k) * x l) * (g v * M v k l) := by
      funext v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [integral_const_mul]
        ring
      · intro l _
        exact (hint k l).const_mul _
    · intro k _
      exact integrable_finsetSum _ (fun l _ => (hint k l).const_mul _)
  rw [hid]
  calc ‖∫ v, g v * (star y ⬝ᵥ (M v *ᵥ x)) ∂μ‖
      ≤ ∫ v, ‖g v * (star y ⬝ᵥ (M v *ᵥ x))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, ‖g v‖ * (β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ *
          ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖) ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => norm_nonneg _))
          (hg.norm.mul_const _)
        filter_upwards [hMb] with v hv
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have h1 := norm_dot_le y (M v *ᵥ x)
        have h2 := (isBound_iff _ _ hβ).1 hv x
        calc ‖star y ⬝ᵥ (M v *ᵥ x)‖
            ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
                ‖(WithLp.toLp 2 (M v *ᵥ x) : EuclideanSpace ℂ R)‖ := h1
          _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
                (β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ *
                ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ := by ring
    _ = (β * ∫ v, ‖g v‖ ∂μ) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ *
          ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ := by
        rw [integral_mul_const]
        ring

theorem isBound_entry_le_one {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ)
    (h : ∀ i j, ‖M i j‖ ≤ 1) :
    IsBound M (Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) := by
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  unfold normSq
  have key : ∀ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ (Fintype.card n : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
    intro i
    have h1 : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖x j‖ := by
      simp only [mulVec, dotProduct]
      calc ‖∑ j, M i j * x j‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖x j‖ := Finset.sum_le_sum (fun j _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (h i j))
    calc ‖(M *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((Finset.univ : Finset n).card : ℝ) * ∑ j, ‖x j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (Fintype.card n : ℝ) * ∑ j, ‖x j‖ ^ 2 := by rw [Finset.card_univ]
  calc ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ ∑ _i : m, (Fintype.card n : ℝ) * ∑ j, ‖x j‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => key i)
    _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end C1P332

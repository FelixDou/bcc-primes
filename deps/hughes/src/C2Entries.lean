import C2Char
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators

lemma entry_bound {R : Type} [Fintype R] {A : Matrix R R ℂ} {M : ℝ}
    (h : Reg.IsBound A M) (k l : R) : ‖A k l‖ ≤ M := by
  classical
  have hh := h.2 (Pi.single l 1)
  simp only [Matrix.mulVec_single, one_smul] at hh
  have hs : Reg.normSq (Pi.single l (1:ℂ)) = 1 := by simp [Reg.normSq, Pi.single_apply, apply_ite]
  have hcol : MulOpposite.op (1:ℂ) • A.col l = fun i => A i l := by
    ext i
    simp [Matrix.col, MulOpposite.op_one, one_smul]
  rw [hs, mul_one, hcol] at hh
  have hk : ‖A k l‖ ^ 2 ≤ Reg.normSq (fun i => A i l) :=
    (show ‖A k l‖ ^ 2 ≤ ∑ i, ‖A i l‖ ^ 2 from
      Finset.single_le_sum (fun i _ => sq_nonneg ‖A i l‖) (Finset.mem_univ k))
  nlinarith [h.1, norm_nonneg (A k l)]

lemma finite_volume {S : Set ℝ} (hS : S ⊆ Icc 0 1) : volume S < ⊤ :=
  lt_of_le_of_lt (measure_mono hS) (by simp)

lemma entry_integrable {R : Type} [Fintype R] {S : Set ℝ}
    {F : ℝ → Matrix R R ℂ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k l : R) :
    IntegrableOn (fun t => F t k l) S := by
  apply IntegrableOn.of_bound (finite_volume hsub) ((hc k l).aestronglyMeasurable hS) M
  filter_upwards [ae_restrict_mem hS] with t ht
  exact entry_bound (hF t ht) k l

lemma entry_phase_integrable {R : Type} [Fintype R] {S : Set ℝ}
    {F : ℝ → Matrix R R ℂ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k l : R) (a b : ℤ) :
    IntegrableOn (fun t => F t k l * phase b a t) S := by
  apply IntegrableOn.of_bound (finite_volume hsub)
    (((hc k l).mul (phase_cont a b).continuousOn).aestronglyMeasurable hS) M
  filter_upwards [ae_restrict_mem hS] with t ht
  simpa only [Pi.mul_apply, norm_mul, phase_norm, mul_one] using entry_bound (hF t ht) k l

lemma bilinear_bound {R : Type} [Fintype R] {A : Matrix R R ℂ} {M : ℝ}
    (h : Reg.IsBound A M) (x y : R → ℂ) :
    ‖star y ⬝ᵥ (A *ᵥ x)‖ ≤ M *
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ := by
  calc
    _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
        ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ R)‖ := Reg.norm_dot_le _ _
    _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
        (M * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖) :=
      mul_le_mul_of_nonneg_left ((Reg.isBound_iff _ _ h.1).mp h x) (norm_nonneg _)
    _ = _ := by ring

end C2P

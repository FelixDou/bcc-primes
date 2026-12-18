import C2Output
import C2Pins
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators

theorem bound : C2Bound := by
  intro R _ W S F M hM hS hsub hc hF
  classical
  refine ⟨hM, fun x => ?_⟩
  have hsq (k : R) := output_sq_integrable W x hS hsub hc hF k
  have ho : IntegrableOn (fun t => Reg.normSq (output W x F t)) S := by
    unfold Reg.normSq
    exact integrable_finsetSum _ (fun k _ => hsq k)
  have hb (k : R) :
      (∑ b : W, ‖∫ t in S, output W x F t k * e (-(t * (b:ℤ)))‖ ^ 2) ≤
        ∫ t in S, ‖output W x F t k‖ ^ 2 := by
    rw [Finset.sum_coe_sort W
      (fun b : ℤ => ‖∫ t in S, output W x F t k * e (-(t * (b:ℝ)))‖ ^ 2)]
    exact bessel W hS hsub (output_mem W x hS hsub hc hF k)
  calc
    Reg.normSq (E W S F *ᵥ x) =
        ∑ k : R, ∑ b : W, ‖∫ t in S, output W x F t k * e (-(t * (b:ℤ)))‖ ^ 2 := by
      unfold Reg.normSq
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro b hb
      rw [E_mul W x hS hsub hc hF]
    _ ≤ ∑ k : R, ∫ t in S, ‖output W x F t k‖ ^ 2 :=
      Finset.sum_le_sum (fun k _ => hb k)
    _ = ∫ t in S, Reg.normSq (output W x F t) := by
      unfold Reg.normSq
      exact (integral_finsetSum _ (fun k _ => hsq k)).symm
    _ ≤ ∫ t in S, M ^ 2 * Reg.normSq (poly W x t) := by
      apply integral_mono_ae ho ((poly_energy_integrable W x hsub).const_mul (M^2))
      filter_upwards [ae_restrict_mem hS] with t ht
      exact (hF t ht).2 (poly W x t)
    _ = M ^ 2 * ∫ t in S, Reg.normSq (poly W x t) := integral_const_mul _ _
    _ ≤ M ^ 2 * Reg.normSq x := mul_le_mul_of_nonneg_left (poly_energy_le W x hsub) (sq_nonneg _)

theorem main : C2 := ⟨pins, bound⟩

theorem bilinear_E {R : Type} [Fintype R] (W : Finset ℤ) (S : Set ℝ)
    (F : ℝ → Matrix R R ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (x y : R × W → ℂ) :
    ‖star y ⬝ᵥ (E W S F *ᵥ x)‖ ≤ M *
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (R × W))‖ *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (R × W))‖ :=
  bilinear_bound (bound R W S F M hM hS hsub hc hF) x y

end C2P

import C2Parseval
import C2Entries
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators
noncomputable def poly {R : Type} (W : Finset ℤ) (x : R × W → ℂ) (t : ℝ) : R → ℂ :=
  fun k => synth W (fun a => x (k,a)) t
lemma poly_cont {R : Type} (W : Finset ℤ) (x : R × W → ℂ) (k : R) :
    Continuous (fun t => poly W x t k) := synth_cont _ _
lemma poly_energy_cont {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ) :
    Continuous (fun t => Reg.normSq (poly W x t)) := by
  unfold Reg.normSq
  exact continuous_finsetSum _ (fun k _ => (poly_cont W x k).norm.pow 2)
lemma poly_parseval {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ) :
    (∫ t in Icc (0:ℝ) 1, Reg.normSq (poly W x t)) = Reg.normSq x := by
  unfold Reg.normSq
  have hi (k : R) : IntegrableOn (fun t : ℝ => ‖poly W x t k‖ ^ 2) (Icc 0 1) :=
    ((poly_cont W x k).norm.pow 2).continuousOn.integrableOn_Icc
  rw [integral_finsetSum (μ := volume.restrict (Icc (0:ℝ) 1))
    (f := fun k : R => fun t : ℝ => ‖poly W x t k‖ ^ 2) _ (fun k _ => hi k)]
  simp only [poly, parseval]
  rw [Fintype.sum_prod_type]
lemma poly_energy_integrable {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {S : Set ℝ} (hsub : S ⊆ Icc 0 1) :
    IntegrableOn (fun t => Reg.normSq (poly W x t)) S :=
  ((poly_energy_cont W x).continuousOn.integrableOn_Icc).mono_set hsub
lemma poly_energy_le {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {S : Set ℝ} (hsub : S ⊆ Icc 0 1) :
    (∫ t in S, Reg.normSq (poly W x t)) ≤ Reg.normSq x := by
  rw [← poly_parseval W x]
  apply setIntegral_mono_set ((poly_energy_cont W x).continuousOn.integrableOn_Icc)
  · exact Filter.Eventually.of_forall (fun t => Reg.normSq_nonneg' _)
  · exact Filter.Eventually.of_forall (fun t ht => hsub ht)
lemma synth_bound (W : Finset ℤ) (x : W → ℂ) (t : ℝ) :
    ‖synth W x t‖ ≤ ∑ a : W, ‖x a‖ := by
  unfold synth
  calc _ ≤ ∑ a : W, ‖x a * e (t * (a:ℤ))‖ := norm_sum_le _ _
       _ = _ := by simp only [norm_mul, e_norm, mul_one]
end C2P

import C2Synthesis
import C2L2
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators

lemma memLp_on {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    {f : ℝ → ℂ} (hc : ContinuousOn f S) (C : ℝ) (hC : ∀ t ∈ S, ‖f t‖ ≤ C) :
    MemLp f 2 (volume.restrict S) := by
  letI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using finite_volume hsub⟩
  apply MemLp.of_bound (hc.aestronglyMeasurable hS) C
  filter_upwards [ae_restrict_mem hS] with t ht
  exact hC t ht

noncomputable def output {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    (F : ℝ → Matrix R R ℂ) (t : ℝ) : R → ℂ := F t *ᵥ poly W x t

lemma output_mem {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {F : ℝ → Matrix R R ℂ} {S : Set ℝ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k : R) :
    MemLp (fun t => output W x F t k) 2 (volume.restrict S) := by
  classical
  unfold output Matrix.mulVec dotProduct
  apply memLp_finsetSum
  intro l hl
  apply memLp_on hS hsub ((hc k l).mul (poly_cont W x l).continuousOn)
    (M * ∑ a : W, ‖x (l,a)‖)
  intro t ht
  change ‖F t k l * poly W x t l‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul (entry_bound (hF t ht) k l) (synth_bound W (fun a => x (l,a)) t)
    (norm_nonneg _) (hF t ht).1

lemma output_expand {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    (F : ℝ → Matrix R R ℂ) (t : ℝ) (k : R) (b : ℤ) :
    output W x F t k * e (-(t * (b:ℝ))) =
      ∑ la : R × W, (F t k la.1 * phase b (la.2:ℤ) t) * x la := by
  classical
  simp only [output, Matrix.mulVec, dotProduct, poly, synth, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro a ha
  rw [phase_split, e_star]
  ring

lemma E_mul {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {F : ℝ → Matrix R R ℂ} {S : Set ℝ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k : R) (b : W) :
    (E W S F *ᵥ x) (k,b) =
      ∫ t in S, output W x F t k * e (-(t * (b:ℤ))) := by
  classical
  simp_rw [output_expand]
  rw [integral_finsetSum _ (fun la _ =>
    (entry_phase_integrable hS hsub hc hF k la.1 (la.2:ℤ) (b:ℤ)).mul_const (x la))]
  simp only [integral_mul_const, Matrix.mulVec, dotProduct, E]

lemma output_sq_integrable {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {F : ℝ → Matrix R R ℂ} {S : Set ℝ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k : R) :
    IntegrableOn (fun t => ‖output W x F t k‖ ^ 2) S :=
  (memLp_two_iff_integrable_sq_norm (output_mem W x hS hsub hc hF k).aestronglyMeasurable).mp
    (output_mem W x hS hsub hc hF k)

end C2P

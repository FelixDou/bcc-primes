import RootEdgeMassEnvelope487
namespace MassKernel535
open Reg Count Dirty Engine EngineRoot RootEdge487 MeasureTheory

theorem env_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hη0 : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  unfold env
  split_ifs with hd hs
  · have hdpos : 0 < (Dd : ℝ) := by linarith [hs.1, hs.2]
    have hscale : |k.d0 / Dd| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hs.2]) hdpos.le)]
      exact (div_le_one hdpos).2 hs.1
    simp only [mul_one, abs_mul]
    calc |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| *
            |k.η ((b : ℝ) / k.Y)| * |k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)|
        ≤ 1 * ηm * ηm * ψm := by gcongr; exact hη _; exact hη _; exact hψ _
      _ = ηm ^ 2 * ψm := by ring
  · simp; positivity
  · simp; positivity

theorem raw_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : ‖PsiRaw k z z' Dd a b‖ ≤ ηm ^ 2 * ψm := by
  unfold PsiRaw
  split_ifs
  · simpa using env_bound k ηm ψm hη hψ z z' Dd a b
  · simp; exact mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (hψ 0))


lemma cmp_bound (L A0 Y : ℝ) (n : ℤ) : ‖cmpM1 L A0 Y n‖ ≤ 1 := by
  have hs : M1 L A0 Y ⊆ Set.Ico (0:ℝ) 1 := fun _ h => ⟨h.1,h.2.1⟩
  have hm : volume (M1 L A0 Y) ≤ 1 := (measure_mono hs).trans (by simp)
  calc ‖cmpM1 L A0 Y n‖ ≤ 1 * volume.real (M1 L A0 Y) := by
        unfold cmpM1
        apply norm_setIntegral_le_of_norm_le_const (hm.trans_lt (by simp))
        intro θ _
        simp [Complex.norm_exp]
    _ ≤ 1 := by simpa only [one_mul, Measure.real, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) hm

lemma comp_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm)
    (hc : ∀ n, ‖k.cmp n‖ ≤ 1) (z z' : Vec) (D a b : ℕ) :
    ‖PsiComp k z z' D a b‖ ≤ ηm ^ 2 * ψm := by
  rw [PsiComp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |env k z z' D a b| * ‖k.cmp (det z z' / D - b + a)‖ ≤
      (ηm ^ 2 * ψm) * 1 :=
        mul_le_mul (env_bound k ηm ψm hη hψ z z' D a b) (hc _) (norm_nonneg _)
          (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (hψ 0)))
    _ = _ := mul_one _

lemma model_bound (F : Fixed) (k : Kern)
    (hη : ∀ t, |k.η t| ≤ F.ηm) (hψ : ∀ t, |k.ψ1 t| ≤ F.ψm)
    (hc : ∀ n, ‖k.cmp n‖ ≤ 1) (comp rev : Bool) (z z' : Vec) (D a b : ℕ) :
    ‖modelK k comp rev z z' D a b‖ ≤ W F := by
  have hs : F.ηm ^ 2 * F.ψm ≤ W F := by
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)).trans (le_max_right _ _)
  cases comp <;> cases rev <;> simp only [modelK, Bool.false_eq_true, ite_false, ite_true]
  · exact (raw_bound k F.ηm F.ψm hη hψ _ _ _ _ _).trans hs
  · exact (raw_bound k F.ηm F.ψm hη hψ _ _ _ _ _).trans hs
  · exact (comp_bound k F.ηm F.ψm hη hψ hc _ _ _ _ _).trans hs
  · exact (comp_bound k F.ηm F.ψm hη hψ hc _ _ _ _ _).trans hs

lemma edge_nonneg (X : Data) : 0 ≤ edgeC X := by
  unfold edgeC Vb
  positivity

lemma weight_bound (F : Fixed) (X : Data) (k : Kern)
    (hη : ∀ t, |k.η t| ≤ F.ηm) (hψ : ∀ t, |k.ψ1 t| ≤ F.ψm)
    (hc : ∀ n, ‖k.cmp n‖ ≤ 1) (comp rev : Bool) (p : Key X) :
    weight X k comp rev p ≤ edgeC X * W F := by
  rw [weight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (edge_nonneg X)]
  exact mul_le_mul_of_nonneg_left (model_bound F k hη hψ hc comp rev _ _ _ _ _) (edge_nonneg X)

end MassKernel535

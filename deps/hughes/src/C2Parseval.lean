import C2Char
namespace C2P
open CleanC2 MeasureTheory Set
open scoped BigOperators
noncomputable def synth (W : Finset ℤ) (x : W → ℂ) (t : ℝ) : ℂ :=
  ∑ a : W, x a * e (t * (a : ℤ))
lemma synth_cont (W : Finset ℤ) (x : W → ℂ) : Continuous (synth W x) := by
  unfold synth
  exact continuous_finsetSum _ (fun a _ => continuous_const.mul (e_cont.comp (by fun_prop)))
lemma continuous_integral_sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℂ)
    (hc : ∀ i, Continuous (f i)) :
    (∫ t in Icc (0:ℝ) 1, ∑ i, f i t) = ∑ i, ∫ t in Icc (0:ℝ) 1, f i t :=
  integral_finsetSum _ (fun i _ => (hc i).continuousOn.integrableOn_Icc)
lemma normSq_complex (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  simpa only [starRingEnd_apply, Complex.ofReal_pow] using (Complex.mul_conj' z).symm
lemma parseval (W : Finset ℤ) (x : W → ℂ) :
    (∫ t in Icc (0:ℝ) 1, ‖synth W x t‖ ^ 2) = ∑ a : W, ‖x a‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he (t : ℝ) : ((‖synth W x t‖ ^ 2:ℝ):ℂ) =
      ∑ b : W, ∑ a : W, (star (x b) * x a) * phase (b:ℤ) (a:ℤ) t := by
    rw [normSq_complex]
    simp only [synth, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro a ha
    rw [phase_split]
    ring
  simp_rw [he]
  have hterm (b a : W) : Continuous (fun t : ℝ => (star (x b) * x a) * phase (b:ℤ) (a:ℤ) t) :=
    continuous_const.mul (phase_cont _ _)
  rw [continuous_integral_sum (fun b t => ∑ a : W, (star (x b) * x a) * phase (b:ℤ) (a:ℤ) t)
    (fun b => continuous_finsetSum _ (fun a _ => hterm b a))]
  simp_rw [continuous_integral_sum (fun a t => (star (x _) * x a) * phase (_:ℤ) (a:ℤ) t)
    (fun a => hterm _ a)]
  simp_rw [integral_const_mul, integral_phase_Icc]
  have hval (a b : W) : ((a:ℤ) = (b:ℤ)) ↔ a = b := Subtype.val_inj
  simp only [hval]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  apply Finset.sum_congr rfl
  intro a ha
  simpa only [Complex.ofReal_pow] using (mul_comm (star (x a)) (x a)).trans (normSq_complex (x a)).symm
end C2P

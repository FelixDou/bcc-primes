import ArcL2Plan

namespace SparseWork775
open ArcsMV ArcsAL MeasureTheory Set Filter Asymptotics

lemma eventually_sizes (B c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧
      c * Real.log x ^ B ≤ x ∧ c / 2 ≤ x ^ (1/6 : ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop B (by norm_num : 0 < (1 : ℝ))).const_mul_left c
  have he := ho.def (by norm_num : 0 < (1 : ℝ))
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/6 : ℝ))).eventually
    (eventually_ge_atTop (c/2))
  filter_upwards [he, ht, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hh hpow hx hL
  refine ⟨hx, hL, ?_, hpow⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) _)),
    Real.rpow_one, abs_of_nonneg (by linarith : 0 ≤ x), one_mul] using hh

lemma dpoly_continuous (J : ℕ) (a : ℕ → ℂ) : Continuous (dpoly J a) := by
  unfold dpoly
  apply continuous_finsetSum
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  apply continuous_const.mul
  apply Continuous.const_cpow (by fun_prop)
  left
  exact_mod_cast hn0.ne'

lemma nbe_continuous (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) :
    Continuous (Nbe N q χ β) :=
  continuous_const.mul (dpoly_continuous _ _)

lemma ps_le_two (P : ℝ) (hP : 0 < P) (Pset : Finset ℕ) (w : ℕ → ℂ)
    (hPset : ∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P)
    (hw : ∀ p : ℕ, ‖w p‖ ≤ 1) (v : ℝ) : ‖Ps P Pset w v‖ ≤ 2 := by
  have hsub : Pset ⊆ Finset.Icc 1 ⌊2 * P⌋₊ := by
    intro p hp
    obtain ⟨hpr, -, hlt⟩ := hPset p hp
    rw [Finset.mem_Icc]
    exact ⟨hpr.one_lt.le, Nat.le_floor hlt.le⟩
  have hcard : (Pset.card : ℝ) ≤ 2 * P := by
    have h1 : Pset.card ≤ ⌊2 * P⌋₊ := by
      simpa using Finset.card_le_card hsub
    calc (Pset.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * P := Nat.floor_le (by positivity)
  have hsum : ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ ≤ Pset.card := by
    calc ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖
        ≤ ∑ p ∈ Pset, ‖w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Pset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp0 : 0 < p := (hPset p hp).1.pos
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp0]
          simpa using hw p
      _ = Pset.card := by simp
  unfold Ps
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
  calc P⁻¹ * ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ ≤ P⁻¹ * (2 * P) := by
        gcongr; exact hsum.trans hcard
    _ = 2 := by field_simp

lemma cell_maxima (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ τ : ℤ → ℝ, ∀ n : ℤ, (n : ℝ) ≤ τ n ∧ τ n ≤ (n : ℝ) + 1 ∧
      ∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1), g t ≤ g (τ n) := by
  have hh : ∀ n : ℤ, ∃ v : ℝ, (n : ℝ) ≤ v ∧ v ≤ (n : ℝ)+1 ∧
      ∀ t ∈ Icc (n : ℝ) ((n : ℝ)+1), g t ≤ g v := by
    intro n
    obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : (n : ℝ) ≤ (n : ℝ)+1)) hg.continuousOn
    exact ⟨v, hv.1, hv.2, hmax⟩
  choose τ hτ using hh
  exact ⟨τ, hτ⟩

lemma cell_integral_bound (R : ℝ) (S : Finset ℤ) (F : ℝ → ℝ) (a : ℤ → ℝ)
    (hR : 0 ≤ R) (hF : ∀ t, 0 ≤ F t) (ha : ∀ n ∈ S, 0 ≤ a n)
    (hcover : ∀ t ∈ Icc (-R) R, F t ≠ 0 →
      ∃ n ∈ S, t ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧ F t ≤ a n) :
    (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, a n := by
  classical
  let H : ℝ → ℝ := fun t => ∑ n ∈ S, (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t
  have hci : ∀ n ∈ S, Integrable ((Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ : ℝ => a n)) := by
    intro n hn
    exact (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hH : Integrable H := integrable_finsetSum S hci
  have hH0 : ∀ t, 0 ≤ H t := by
    intro t
    apply Finset.sum_nonneg
    intro n hn
    exact indicator_nonneg (fun _ _ => ha n hn) t
  have hle : ∀ t, (Ioc (-R) R).indicator F t ≤ H t := by
    intro t
    by_cases ht : t ∈ Ioc (-R) R
    · rw [indicator_of_mem ht]
      by_cases hz : F t = 0
      · rw [hz]; exact hH0 t
      · obtain ⟨n, hn, htn, hFn⟩ := hcover t ⟨ht.1.le, ht.2⟩ hz
        calc
          F t ≤ a n := hFn
          _ = (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t := (indicator_of_mem htn (fun _ : ℝ => a n)).symm
          _ ≤ H t := by
            apply Finset.single_le_sum (f := fun j : ℤ => (Icc (j : ℝ) ((j : ℝ)+1)).indicator (fun _ => a j) t) _ hn
            intro j hj
            exact indicator_nonneg (fun _ _ => ha j hj) t
    · rw [indicator_of_notMem ht]
      exact hH0 t
  have hi := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => indicator_nonneg (fun t _ => hF t) t))
    hH (Filter.Eventually.of_forall hle)
  rw [integral_indicator measurableSet_Ioc] at hi
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  calc
    (∫ t in Ioc (-R) R, F t) ≤ ∫ t, H t := hi
    _ = ∑ n ∈ S, a n := by
      rw [show (∫ t, H t) = ∑ n ∈ S, ∫ t, (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t from
        integral_finsetSum S hci]
      apply Finset.sum_congr rfl
      intro n hn
      rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp [measureReal_def, Real.volume_Icc]

end SparseWork775

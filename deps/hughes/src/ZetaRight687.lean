import ZsPlan

/-! Proof of the frozen ArcsZSPlan.ZetaRight, the paper line 1097.
Port of the unit draft stored on graph n31 (SHA-256 646ea5de...),
with all local declarations in a fresh namespace. The frozen definitions
are imported without alteration. The analytic argument proves C=4;
the exact frozen statement uses C=5 and is discharged by main.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Complex Finset Filter MeasureTheory Asymptotics
open scoped Topology

namespace ArcsZetaRight687

def point (σ τ : ℝ) : ℂ := (σ : ℂ) + (τ : ℂ) * I

@[simp] lemma point_re (σ τ : ℝ) : (point σ τ).re = σ := by simp [point]
@[simp] lemma point_im (σ τ : ℝ) : (point σ τ).im = τ := by simp [point]

def psum (s : ℂ) (M : ℕ) : ℂ := ∑ n ∈ Icc 1 M, (n : ℂ) ^ (-s)

lemma point_ne_one {σ τ : ℝ} (hτ : 1 ≤ |τ|) : point σ τ ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [point_im, one_im] at him
  rw [him, abs_zero] at hτ
  linarith

/-- The existing generic L-series integral bridge specializes to zeta. -/
lemma zeta_floor {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hcount (n : ℕ) : (∑ k ∈ Icc 1 n, (1 : ℂ)) = n := by simp
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
    simp only [hcount, Real.rpow_one]
    exact isBigO_iff.mpr ⟨1, Eventually.of_forall (fun n ↦ by simp)⟩
  rw [← LSeries_one_eq_riemannZeta hs]
  simpa only [Pi.one_apply, hcount] using
    LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs
      (LSeriesSummable_one_iff.mpr hs) hO

/-- Boundary extension costs only continuity, since the height excludes the pole. -/
lemma extend_to_boundary (C : ℝ)
    (h : ∀ σ τ : ℝ, 1 < σ → 1 ≤ |τ| →
      ‖riemannZeta (point σ τ)‖ ≤ C * Real.log (|τ| + 2)) :
    ∀ σ τ : ℝ, 1 ≤ σ → 1 ≤ |τ| →
      ‖riemannZeta (point σ τ)‖ ≤ C * Real.log (|τ| + 2) := by
  intro σ τ hσ hτ
  have hc : ContinuousAt (fun x : ℝ ↦ ‖riemannZeta (point x τ)‖) σ := by
    apply ContinuousAt.norm
    have hp : ContinuousAt (fun x : ℝ ↦ point x τ) σ := by unfold point; fun_prop
    have hz : ContinuousAt riemannZeta (point σ τ) :=
      (differentiableAt_riemannZeta (point_ne_one (σ := σ) (τ := τ) hτ)).continuousAt
    exact ContinuousAt.comp (f := fun x : ℝ ↦ point x τ) (g := riemannZeta) hz hp
  apply hc.continuousWithinAt.closure_le
    (s := Set.Ioi (1 : ℝ)) (g := fun _ ↦ C * Real.log (|τ| + 2))
    (by simpa only [closure_Ioi, Set.mem_Ici] using hσ)
    continuousWithinAt_const
  intro x hx
  exact h x τ hx hτ

lemma norm_point_le {σ τ : ℝ} (hσ : 0 ≤ σ) :
    ‖point σ τ‖ ≤ σ + |τ| := by
  simpa only [point_re, point_im, abs_of_nonneg hσ] using
    Complex.norm_le_abs_re_add_abs_im (point σ τ)

lemma psum_le_harmonic {s : ℂ} (hs : 1 ≤ s.re) (M : ℕ) :
    ‖psum s M‖ ≤ (harmonic M : ℝ) := by
  calc
    ‖psum s M‖ ≤ ∑ n ∈ Icc 1 M, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 M, (n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        neg_re, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ = (harmonic M : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- Integrability needed to split the floor integral at a finite cutoff. -/
lemma integrable_floor {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hm : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) := by fun_prop
  refine (integrableOn_Ioi_rpow_of_lt (show -s.re < -1 by linarith) zero_lt_one).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [norm_mul, norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  calc
    (⌊t⌋₊ : ℝ) * t ^ (-(s + 1)).re ≤ t * t ^ (-(s + 1)).re := by
      exact mul_le_mul_of_nonneg_right (Nat.floor_le ht0.le) (Real.rpow_nonneg ht0.le _)
    _ = t ^ (-s.re) := by
      calc
        t * t ^ (-(s + 1)).re = t ^ (1 : ℝ) * t ^ (-(s + 1)).re := by rw [Real.rpow_one]
        _ = t ^ (1 + (-(s + 1)).re) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (-s.re) := by congr 1; simp

def coef : ℕ → ℂ := fun n ↦ if n = 0 then 0 else 1

lemma coef_sum (n : ℕ) : (∑ k ∈ Icc 0 n, coef k) = (n : ℂ) := by
  rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp)]
  simp only [coef, ite_true, zero_add]
  have hc : ∀ k ∈ Icc 1 n, (if k = 0 then (0 : ℂ) else 1) = 1 := by
    intro k hk
    rw [ite_eq_right (by have := (mem_Icc.mp hk).1; omega)]
  rw [sum_congr rfl hc]
  simp

lemma finite_abel {s : ℂ} (hs : 1 < s.re) {M : ℕ} (hM : 1 ≤ M) :
    psum s M = (M : ℂ) ^ (1 - s) +
      s * ∫ t in Set.Ioc (1 : ℝ) M, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (ne_zero_of_re_pos (by linarith))
  have hd (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) M) :
      deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t = -s * (t : ℂ) ^ (-(s + 1)) := by
    rw [Complex.deriv_ofReal_cpow_const (by linarith [ht.1]) hs0]
    congr 2
    ring
  have hi : IntegrableOn (deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s))) (Set.Icc (1 : ℝ) M) := by
    apply IntegrableOn.congr_fun
      (f := fun t : ℝ ↦ -s * (t : ℂ) ^ (-(s + 1))) _ (fun t ht ↦ (hd t ht).symm) measurableSet_Icc
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro t ht
    exact continuousWithinAt_const.mul
      (continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [ht.1]))).continuousWithinAt
  have ha := sum_mul_eq_sub_integral_mul₀' coef (by simp [coef]) M
    (fun t ht ↦ (hasDerivAt_ofReal_cpow_const (by linarith [ht.1]) hs0).differentiableAt) hi
  have hsum : (∑ k ∈ Icc 0 M, (k : ℂ) ^ (-s) * coef k) = psum s M := by
    rw [← insert_Icc_add_one_left_eq_Icc M.zero_le, sum_insert (by simp)]
    simp only [coef, ite_true, mul_zero, zero_add]
    apply sum_congr rfl
    intro k hk
    rw [ite_eq_right (by have := (mem_Icc.mp hk).1; omega), mul_one]
  simp only [Complex.ofReal_natCast] at ha
  rw [hsum, coef_sum] at ha
  have heq : (∫ t in Set.Ioc (1 : ℝ) M,
      deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, coef k) =
      -s * ∫ t in Set.Ioc (1 : ℝ) M, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hd t ⟨ht.1.le, ht.2⟩, coef_sum]
    ring
  rw [heq] at ha
  rw [ha, neg_mul, sub_neg_eq_add]
  congr 1
  rw [show (1 : ℂ) - s = -s + 1 by ring,
    Complex.cpow_add _ _ (by exact_mod_cast (show M ≠ 0 by omega)), Complex.cpow_one]

def errorIntegrand (s : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) - (⌊t⌋₊ : ℂ)) * (t : ℂ) ^ (-(s + 1))

lemma error_norm_le {s : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    ‖errorIntegrand s t‖ ≤ t ^ (-(s.re + 1)) := by
  by_cases ht0 : t = 0
  · subst t
    simp only [errorIntegrand, Nat.floor_zero, Nat.cast_zero, Complex.ofReal_zero,
      sub_self, zero_mul, norm_zero]
    exact Real.rpow_nonneg (by norm_num) _
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hn : ‖(t : ℂ) - (⌊t⌋₊ : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  rw [errorIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simpa only [neg_re, add_re, one_re, one_mul] using
    mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg ht (-(s + 1)).re)

lemma integrable_error {s : ℂ} (hs : 0 < s.re) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (errorIntegrand s) (Set.Ioi m) := by
  have hmeas : Measurable (errorIntegrand s) := by unfold errorIntegrand; fun_prop
  refine (integrableOn_Ioi_rpow_of_lt (show -(s.re + 1) < -1 by linarith) hm).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact error_norm_le (le_of_lt (hm.trans ht))

lemma mul_cpow (s : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
  rw [show -s = 1 + -(s + 1) by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]

/-- Explicit cutoff formula, obtained from the existing L-series integral. -/
lemma cutoff_formula {s : ℂ} (hs : 1 < s.re) {M : ℕ} (hM : 1 ≤ M) :
    riemannZeta s = psum s M + (M : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ t in Set.Ioi (M : ℝ), errorIntegrand s t := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hMr
  let F : ℝ → ℂ := fun t ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hF : IntegrableOn F (Set.Ioi 1) := integrable_floor hs
  have hsplit : (∫ t in Set.Ioi (1 : ℝ), F t) =
      (∫ t in Set.Ioc (1 : ℝ) M, F t) + (∫ t in Set.Ioi (M : ℝ), F t) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF.mono_set Set.Ioc_subset_Ioi_self) (hF.mono_set (Set.Ioi_subset_Ioi hMr)),
      Set.Ioc_union_Ioi_eq_Ioi hMr]
  have htail : (∫ t in Set.Ioi (M : ℝ), F t) =
      (M : ℂ) ^ (1 - s) / (s - 1) - ∫ t in Set.Ioi (M : ℝ), errorIntegrand s t := by
    have hpow : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp only [neg_re]; linarith) hM0
    have he : IntegrableOn (errorIntegrand s) (Set.Ioi (M : ℝ)) :=
      integrable_error (by linarith) hM0
    have hid : (∫ t in Set.Ioi (M : ℝ), F t) =
        (∫ t in Set.Ioi (M : ℝ), (t : ℂ) ^ (-s)) -
          ∫ t in Set.Ioi (M : ℝ), errorIntegrand s t := by
      rw [← integral_sub hpow he]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [F, errorIntegrand]
      rw [← mul_cpow s (hM0.trans ht)]
      ring
    rw [hid, integral_Ioi_cpow_of_lt (by simp only [neg_re]; linarith) hM0]
    congr 1
    rw [show -s + 1 = 1 - s by ring, show 1 - s = -(s - 1) by ring]
    exact neg_div_neg_eq _ _
  have hz := zeta_floor hs
  change riemannZeta s = s * ∫ t in Set.Ioi (1 : ℝ), F t at hz
  rw [hsplit, htail] at hz
  have hp := finite_abel hs hM
  change psum s M = (M : ℂ) ^ (1 - s) + s * ∫ t in Set.Ioc (1 : ℝ) M, F t at hp
  have hs1 : s - 1 ≠ 0 := by intro he; have := congrArg Complex.re he; simp at this; linarith
  rw [hz, hp]
  field_simp
  ring

lemma error_integral_bound {s : ℂ} (hs : 0 < s.re) {m : ℝ} (hm : 0 < m) :
    ‖∫ t in Set.Ioi m, errorIntegrand s t‖ ≤ m ^ (-s.re) / s.re := by
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi m) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hm
  calc
    _ ≤ ∫ t in Set.Ioi m, t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact error_norm_le (le_of_lt (hm.trans ht))
    _ = m ^ (-s.re) / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hm]
      rw [show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq]

lemma pole_bound {σ τ : ℝ} (hσ : 1 ≤ σ) (hτ : 1 ≤ |τ|) {M : ℕ} (hM : 1 ≤ M) :
    ‖(M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1)‖ ≤ 1 := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hMr
  have hd : |τ| ≤ ‖point σ τ - 1‖ := by simpa using Complex.abs_im_le_norm (point σ τ - 1)
  rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0]
  apply (div_le_one (show 0 < ‖point σ τ - 1‖ by linarith)).mpr
  calc
    (M : ℝ) ^ (1 - point σ τ).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hMr (by simp; linarith)
    _ ≤ ‖point σ τ - 1‖ := hτ.trans hd

lemma remainder_bound {σ τ : ℝ} (hσ : 1 ≤ σ) {M : ℕ}
    (hM : |τ| + 1 ≤ (M : ℝ)) :
    ‖point σ τ‖ * ((M : ℝ) ^ (-σ) / σ) ≤ 1 := by
  have hσ0 : 0 < σ := by linarith
  have hMr : (1 : ℝ) ≤ M := by linarith [abs_nonneg τ]
  have hM0 : (0 : ℝ) < M := by linarith
  have hp : (M : ℝ) ^ (-σ) ≤ (M : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  calc
    _ ≤ (σ + |τ|) * ((M : ℝ) ^ (-1 : ℝ) / σ) := by
      apply mul_le_mul (norm_point_le hσ0.le)
        (div_le_div_of_nonneg_right hp hσ0.le)
        (div_nonneg (Real.rpow_nonneg hM0.le _) hσ0.le)
      positivity
    _ = (σ + |τ|) / (σ * M) := by rw [Real.rpow_neg_one]; ring
    _ ≤ 1 := by
      apply (div_le_one (mul_pos hσ0 hM0)).mpr
      have hpM := mul_le_mul_of_nonneg_left hM hσ0.le
      have hστ := mul_nonneg (sub_nonneg.mpr hσ) (abs_nonneg τ)
      nlinarith

lemma log_height_one {t : ℝ} (ht : 1 ≤ t) : 1 ≤ Real.log (t + 2) := by
  apply (Real.le_log_iff_exp_le (show 0 < t + 2 by linarith)).mpr
  exact Real.exp_one_lt_three.le.trans (by linarith)

/-- Strict half-plane estimate. The cutoff is uniform in the real part. -/
lemma right_strict (σ τ : ℝ) (hσ : 1 < σ) (hτ : 1 ≤ |τ|) :
    ‖riemannZeta (point σ τ)‖ ≤ 4 * Real.log (|τ| + 2) := by
  let M : ℕ := ⌊|τ|⌋₊ + 2
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hMlower : |τ| + 1 ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.lt_floor_add_one |τ|]
  have hMupper : (M : ℝ) ≤ |τ| + 2 := by
    dsimp [M]
    push_cast
    linarith [Nat.floor_le (abs_nonneg τ)]
  have he : ‖point σ τ‖ * ‖∫ t in Set.Ioi (M : ℝ), errorIntegrand (point σ τ) t‖ ≤ 1 := by
    calc
      _ ≤ ‖point σ τ‖ * ((M : ℝ) ^ (-σ) / σ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [point_re] using error_integral_bound
          (s := point σ τ) (by simp; linarith) hM0
      _ ≤ 1 := remainder_bound hσ.le hMlower
  calc
    ‖riemannZeta (point σ τ)‖ =
        ‖psum (point σ τ) M + (M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1) -
          point σ τ * ∫ t in Set.Ioi (M : ℝ), errorIntegrand (point σ τ) t‖ := by
      rw [cutoff_formula (s := point σ τ) (by simp [hσ]) hM]
    _ ≤ ‖psum (point σ τ) M‖ +
        ‖(M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1)‖ +
          ‖point σ τ‖ * ‖∫ t in Set.Ioi (M : ℝ), errorIntegrand (point σ τ) t‖ := by
      have hn := norm_add_le (psum (point σ τ) M)
        ((M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1))
      have ht := norm_sub_le
        (psum (point σ τ) M + (M : ℂ) ^ (1 - point σ τ) / (point σ τ - 1))
        (point σ τ * ∫ t in Set.Ioi (M : ℝ), errorIntegrand (point σ τ) t)
      rw [norm_mul] at ht
      linarith
    _ ≤ (harmonic M : ℝ) + 1 + 1 :=
      add_le_add (add_le_add (psum_le_harmonic (by simp; linarith) M)
        (pole_bound hσ.le hτ hM)) he
    _ ≤ Real.log (|τ| + 2) + 3 := by
      have hh := harmonic_le_one_add_log M
      have hl := Real.log_le_log hM0 hMupper
      linarith
    _ ≤ 4 * Real.log (|τ| + 2) := by linarith [log_height_one hτ]

/-- A stronger C=4 estimate on the entire required range. -/
theorem right (σ τ : ℝ) (hσ : 1 ≤ σ) (hτ : 1 ≤ |τ|) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 4 * Real.log (|τ| + 2) :=
  extend_to_boundary 4 right_strict σ τ hσ hτ

theorem right_five (σ τ : ℝ) (hσ : 1 ≤ σ) (hτ : 1 ≤ |τ|) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 5 * Real.log (|τ| + 2) := by
  have h := right σ τ hσ hτ
  have hl := log_height_one hτ
  linarith

/-- Exact closed statement filed on n14, with no additional hypotheses. -/
theorem main : ArcsZSPlan.ZetaRight := by
  intro σ τ hσ hτ
  exact right_five σ τ hσ hτ


end ArcsZetaRight687

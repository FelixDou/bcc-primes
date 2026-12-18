import RoughPlan

namespace MuCauchy927

open Finset MeasureTheory
open scoped Topology

noncomputable def mu (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)
noncomputable def M (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, mu n

lemma sum_zero (x : ℝ) : (∑ n ∈ Icc 0 ⌊x⌋₊, mu n) = M x := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons]
  simp [mu, M, ← Icc_add_one_left_eq_Ioc]

lemma partial_bound {f F p : ℝ → ℝ} {K t T : ℝ}
    (ht : 2 ≤ t) (htT : t ≤ T)
    (hf : ∀ u ∈ Set.Icc t T, DifferentiableAt ℝ f u)
    (hdf : IntegrableOn (deriv f) (Set.Icc t T))
    (hF : ∀ u ∈ Set.Icc t T, HasDerivAt F (-p u) u)
    (hp : ContinuousOn p (Set.Icc t T))
    (hend : ∀ u ∈ Set.Icc t T, |f u * M u| ≤ K * F u)
    (hint : ∀ u ∈ Set.Icc t T, |deriv f u * M u| ≤ K * p u) :
    |(∑ n ∈ Icc 1 ⌊T⌋₊, f n * mu n) -
      ∑ n ∈ Icc 1 ⌊t⌋₊, f n * mu n| ≤ (2 * K) * F t := by
  have hsum : (∑ n ∈ Icc 1 ⌊T⌋₊, f n * mu n) -
      (∑ n ∈ Icc 1 ⌊t⌋₊, f n * mu n) = ∑ n ∈ Ioc ⌊t⌋₊ ⌊T⌋₊, f n * mu n := by
    have h := sum_Ioc_consecutive (fun n : ℕ => f n * mu n)
      (Nat.zero_le ⌊t⌋₊) (Nat.floor_le_floor htT)
    simp only [← Icc_add_one_left_eq_Ioc, Nat.zero_add] at h ⊢
    linarith
  have hab := sum_mul_eq_sub_sub_integral_mul mu (show 0 ≤ t by linarith) htT hf hdf
  simp_rw [sum_zero] at hab
  rw [← intervalIntegral.integral_of_le htT] at hab
  have hpint : IntervalIntegrable p volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT).2 hp.integrableOn_Icc
  have hFi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (hu : u ∈ Set.uIcc t T) =>
      hF u (by simpa only [Set.uIcc_of_le htT] using hu)) hpint.neg
  rw [intervalIntegral.integral_neg] at hFi
  have hbound : |∫ u in t..T, deriv f u * M u| ≤ ∫ u in t..T, K * p u := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_of_norm_le (f := fun u => deriv f u * M u) htT
        (Filter.Eventually.of_forall (fun u hu => by
          simpa only [Real.norm_eq_abs] using hint u ⟨hu.1.le, hu.2⟩))
        (hpint.const_mul K))
  rw [intervalIntegral.integral_const_mul] at hbound
  have htri : |f T * M T - f t * M t - ∫ u in t..T, deriv f u * M u| ≤
      |f T * M T| + |f t * M t| + |∫ u in t..T, deriv f u * M u| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hFi' : (∫ u in t..T, p u) = F t - F T := by linarith
  rw [hFi'] at hbound
  rw [hsum, hab]
  nlinarith [hend T ⟨htT, le_rfl⟩, hend t ⟨le_rfl, htT⟩]

lemma f0_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => 1 / x) (-1 / u ^ 2) u := by
  simpa only [neg_div, one_div] using (hasDerivAt_inv hu.ne')

lemma f1_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => Real.log x / x) ((1 - Real.log u) / u ^ 2) u := by
  have h := (Real.hasDerivAt_log hu.ne').div (hasDerivAt_id u) hu.ne'
  convert h using 1
  · rfl
  · dsimp
    rw [inv_mul_cancel₀ hu.ne', mul_one]

noncomputable def w (j : Bool) (x : ℝ) : ℝ := if j then Real.log x / x else 1 / x
noncomputable def dw (j : Bool) (x : ℝ) : ℝ := if j then (1 - Real.log x) / x ^ 2 else -1 / x ^ 2

lemma w_deriv (j : Bool) {u : ℝ} (hu : 0 < u) : HasDerivAt (w j) (dw j u) u := by
  cases j
  · exact f0_deriv hu
  · exact f1_deriv hu

lemma dw_cont (j : Bool) {t T : ℝ} (ht : 2 ≤ t) : ContinuousOn (dw j) (Set.Icc t T) := by
  intro u hu
  have hu0 : u ≠ 0 := by linarith [hu.1]
  apply ContinuousAt.continuousWithinAt
  cases j
  · exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)
  · exact (continuousAt_const.sub (Real.continuousAt_log hu0)).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)

lemma w_bounds (j : Bool) {u : ℝ} (hu : 2 ≤ u) :
    |w j u| ≤ (1 + Real.log u) / u ∧ |dw j u| ≤ (1 + Real.log u) / u ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
  cases j <;> dsimp [w, dw]
  · constructor
    · rw [abs_div, abs_one, abs_of_pos hu0]
      exact div_le_div_of_nonneg_right (by linarith) hu0.le
    · rw [abs_div, abs_neg, abs_one, abs_of_pos hu2]
      exact div_le_div_of_nonneg_right (by linarith) hu2.le
  · constructor
    · rw [abs_div, abs_of_nonneg hL, abs_of_pos hu0]
      exact div_le_div_of_nonneg_right (by linarith) hu0.le
    · rw [abs_div, abs_of_pos hu2]
      exact div_le_div_of_nonneg_right
        (by simpa only [abs_one, abs_of_nonneg hL] using abs_sub (1 : ℝ) (Real.log u)) hu2.le

lemma weights_bound {F p : ℝ → ℝ} {K t T : ℝ}
    (ht : 2 ≤ t) (htT : t ≤ T)
    (hF : ∀ u ∈ Set.Icc t T, HasDerivAt F (-p u) u)
    (hp : ContinuousOn p (Set.Icc t T))
    (hend : ∀ u ∈ Set.Icc t T, (1 + Real.log u) / u * |M u| ≤ K * F u)
    (hint : ∀ u ∈ Set.Icc t T, (1 + Real.log u) / u ^ 2 * |M u| ≤ K * p u)
    (j : Bool) :
    |(∑ n ∈ Icc 1 ⌊T⌋₊, w j n * mu n) -
      ∑ n ∈ Icc 1 ⌊t⌋₊, w j n * mu n| ≤ (2 * K) * F t := by
  have hd (u : ℝ) (hu : u ∈ Set.Icc t T) : deriv (w j) u = dw j u :=
    (w_deriv j (by linarith [hu.1])).deriv
  apply partial_bound ht htT
    (fun u hu => (w_deriv j (by linarith [hu.1])).differentiableAt)
  · exact ((dw_cont j ht).congr (fun u hu => hd u hu)).integrableOn_Icc
  · exact hF
  · exact hp
  · intro u hu
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (w_bounds j (by linarith [hu.1])).1 (abs_nonneg _)).trans (hend u hu)
  · intro u hu
    rw [hd u hu, abs_mul]
    exact (mul_le_mul_of_nonneg_right (w_bounds j (by linarith [hu.1])).2 (abs_nonneg _)).trans (hint u hu)

lemma rate_weights {r F p : ℝ → ℝ} {D K : ℝ}
    (hM : ∀ u : ℝ, 2 ≤ u → |M u| ≤ D * u * r u)
    (he : ∀ u : ℝ, 2 ≤ u → D * (1 + Real.log u) * r u ≤ K * F u)
    (hi : ∀ u : ℝ, 2 ≤ u → D * (1 + Real.log u) * r u ≤ K * p u * u)
    (hF : ∀ u : ℝ, 2 ≤ u → HasDerivAt F (-p u) u)
    (hp : ∀ t T : ℝ, 2 ≤ t → ContinuousOn p (Set.Icc t T))
    {t T : ℝ} (ht : 2 ≤ t) (htT : t ≤ T) (j : Bool) :
    |(∑ n ∈ Icc 1 ⌊T⌋₊, w j n * mu n) -
      ∑ n ∈ Icc 1 ⌊t⌋₊, w j n * mu n| ≤ (2 * K) * F t := by
  apply weights_bound ht htT (fun u hu => hF u (by linarith [hu.1])) (hp t T ht)
  · intro u hu
    have hu2 : 2 ≤ u := ht.trans hu.1
    have hu0 : 0 < u := by linarith
    have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    calc
      (1 + Real.log u) / u * |M u| ≤
          (1 + Real.log u) / u * (D * u * r u) :=
        mul_le_mul_of_nonneg_left (hM u hu2) (by positivity)
      _ = D * (1 + Real.log u) * r u := by field_simp
      _ ≤ K * F u := he u hu2
  · intro u hu
    have hu2 : 2 ≤ u := ht.trans hu.1
    have hu0 : 0 < u := by linarith
    have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    calc
      (1 + Real.log u) / u ^ 2 * |M u| ≤
          (1 + Real.log u) / u ^ 2 * (D * u * r u) :=
        mul_le_mul_of_nonneg_left (hM u hu2) (by positivity)
      _ = (D * (1 + Real.log u) * r u) / u := by field_simp <;> ring
      _ ≤ (K * p u * u) / u := div_le_div_of_nonneg_right (hi u hu2) hu0.le
      _ = K * p u := mul_div_cancel_right₀ _ hu0.ne'

end MuCauchy927

import MsChain

namespace SmallT754
open Complex Finset MeasureTheory

lemma phase_deriv (t u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => (v : ℂ)^(-((t:ℂ)*I)))
      (-((t:ℂ)*I) * (u:ℂ)^(-((t:ℂ)*I)-1)) u := by
  exact (Complex.hasStrictDerivAt_cpow_const (c := -((t:ℂ)*I))
    (by simpa using hu : (u:ℂ) ∈ Complex.slitPlane)).hasDerivAt.comp_ofReal

lemma phase_norm (t u : ℝ) (hu : 0 < u) :
    ‖(u:ℂ)^(-((t:ℂ)*I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

lemma phase_deriv_norm (t u : ℝ) (hu : 0 < u) :
    ‖deriv (fun v : ℝ => (v:ℂ)^(-((t:ℂ)*I))) u‖ = |t| / u := by
  rw [(phase_deriv t u hu).deriv, norm_mul, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp [Real.rpow_neg_one, div_eq_mul_inv]

lemma phase_deriv_integrable (t U y : ℝ) (hU : 0 < U) :
    IntegrableOn (deriv (fun v : ℝ => (v:ℂ)^(-((t:ℂ)*I)))) (Set.Icc U y) := by
  have hc : ContinuousOn (fun u : ℝ => -((t:ℂ)*I) * (u:ℂ)^(-((t:ℂ)*I)-1))
      (Set.Icc U y) := by
    apply continuousOn_const.mul
    intro u hu
    exact (Complex.continuousAt_ofReal_cpow_const u _
      (Or.inr (ne_of_gt (hU.trans_le hu.1)))).continuousWithinAt
  exact (hc.integrableOn_Icc).congr_fun (fun u hu => (phase_deriv t u (hU.trans_le hu.1)).deriv.symm)
    measurableSet_Icc

lemma sum_Icc_zero (c : ℕ → ℂ) (hc : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 0 n, c k = ∑ k ∈ Icc 1 n, c k := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le n), sum_cons, hc, zero_add,
    ← Icc_add_one_left_eq_Ioc]
  rfl

lemma trivial_sum (c : ℕ → ℂ) (hc : ∀ n, 1 ≤ n → ‖c n‖ ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) : ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ ≤ y := by
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, (1:ℝ) := (norm_sum_le _ _).trans
      (sum_le_sum fun n hn => hc n (mem_Icc.mp hn).1)
    _ = (⌊y⌋₊:ℝ) := by simp
    _ ≤ y := Nat.floor_le hy

lemma abel_bound (c : ℕ → ℂ) (hc0 : c 0 = 0)
    (hc : ∀ n, 1 ≤ n → ‖c n‖ ≤ 1) (t U y D : ℝ)
    (hU : 0 < U) (hUy : U ≤ y) (hD : 0 ≤ D)
    (hprefix : ∀ u : ℝ, U ≤ u → u ≤ y →
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ D * u) :
    ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n * (n:ℂ)^(-((t:ℂ)*I))‖ ≤
      2 * U + (1 + |t|) * D * y := by
  let f : ℝ → ℂ := fun u => (u:ℂ)^(-((t:ℂ)*I))
  have hn : ∀ u, 0 < u → ‖f u‖ = 1 := phase_norm t
  have hab := sum_mul_eq_sub_sub_integral_mul c hU.le hUy
    (fun u hu => (phase_deriv t u (hU.trans_le hu.1)).differentiableAt)
    (phase_deriv_integrable t U y hU)
  simp_rw [sum_Icc_zero c hc0] at hab
  have hsplit : (∑ n ∈ Icc 1 ⌊y⌋₊, c n * f n) =
      (∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n) + ∑ n ∈ Ioc ⌊U⌋₊ ⌊y⌋₊, f n * c n := by
    simp_rw [mul_comm (f _) (c _)]
    have hs : Icc 1 ⌊y⌋₊ = Icc 1 ⌊U⌋₊ ∪ Ioc ⌊U⌋₊ ⌊y⌋₊ := by
      ext n
      have := Nat.floor_le_floor hUy
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    rw [hs, sum_union]
    exact disjoint_left.mpr (by intro n hn hm; simp only [mem_Icc, mem_Ioc] at *; omega)
  have hlow : ‖∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n‖ ≤ U := by
    apply trivial_sum _ _ U hU.le
    intro n hn1
    rw [norm_mul, hn n (by exact_mod_cast (show 0 < n by omega)), mul_one]
    exact hc n hn1
  have hboundary : ‖f U * ∑ n ∈ Icc 1 ⌊U⌋₊, c n‖ ≤ U := by
    rw [norm_mul, hn U hU, one_mul]
    exact trivial_sum c hc U hU.le
  have htop : ‖f y * ∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ ≤ D*y := by
    rw [norm_mul, hn y (hU.trans_le hUy), one_mul]
    exact hprefix y hUy le_rfl
  have hint : ‖∫ u in Set.Ioc U y, deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤
      (y-U) * (|t| *D) := by
    have hb : ∀ u ∈ Set.Ioc U y, ‖deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ |t| *D := by
      intro u hu
      have hu0 := hU.trans hu.1
      rw [norm_mul, phase_deriv_norm t u hu0]
      calc
        |t|/u * ‖∑ n ∈ Icc 1 ⌊u⌋₊, c n‖ ≤ |t|/u * (D*u) :=
          mul_le_mul_of_nonneg_left (hprefix u hu.1.le hu.2) (by positivity)
        _ = |t| *D := by field_simp
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (measure_Ioc_lt_top : volume (Set.Ioc U y) < ⊤) hb
    simpa only [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hUy), mul_comm] using hi
  change ‖∑ n ∈ Icc 1 ⌊y⌋₊, c n * f n‖ ≤ _
  rw [hsplit, hab]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 ⌊U⌋₊, c n * f n‖ +
        (‖f y * ∑ n ∈ Icc 1 ⌊y⌋₊, c n‖ +
          ‖f U * ∑ n ∈ Icc 1 ⌊U⌋₊, c n‖ +
          ‖∫ u in Set.Ioc U y, deriv f u * ∑ n ∈ Icc 1 ⌊u⌋₊, c n‖) := by
      apply (norm_add_le _ _).trans
      apply add_le_add le_rfl
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ U + (D*y + U + (y-U)*(|t| *D)) := by gcongr
    _ ≤ 2*U + (1+|t|)*D*y := by nlinarith [mul_nonneg hU.le (mul_nonneg (abs_nonneg t) hD)]

end SmallT754

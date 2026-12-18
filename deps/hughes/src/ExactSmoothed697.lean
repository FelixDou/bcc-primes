import ZsRoute

open MeasureTheory Complex Filter Set
open scoped Topology

namespace Exact697
open ArcsZSRoute

lemma wt_cont {h x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun x : ℝ => (wt h x : ℂ)) x := by
  have hc : Continuous (fun x : ℝ =>
      (((max (1 + h - x) 0 - max (1 - x) 0) / h : ℝ) : ℂ)) := by
    fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with z hz
  simp [wt, hz]

lemma ker_cont {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    Continuous (fun t : ℝ => ker h ((a : ℂ) + (t : ℂ) * I)) := by
  unfold ArcsZSRoute.ker
  apply Continuous.div
  · apply Continuous.sub _ continuous_const
    apply Continuous.const_cpow (by fun_prop)
    left
    exact_mod_cast (show 1 + h ≠ 0 by linarith)
  · fun_prop
  · intro t
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact_mod_cast hh.ne'
      · intro e
        have := congrArg Complex.re e
        simp at this
        linarith
    · intro e
      have := congrArg Complex.re e
      simp at this
      linarith

lemma ker_int (hd : KernelDom) {h a : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) :
    Integrable (fun t : ℝ => ker h ((a : ℂ) + (t : ℂ) * I)) := by
  apply ((integrable_inv_one_add_sq.const_mul (16 / h))).mono'
    (ker_cont hh (by linarith)).aestronglyMeasurable
  filter_upwards [] with t
  convert hd h a t hh hh1 ha ha2 using 1 <;> simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

lemma wt_inversion (hm : MellinW) (hd : KernelDom) {h a x : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hx : 0 < x) :
    (wt h x : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I)) *
        ker h ((a : ℂ) + (t : ℂ) * I) := by
  have ha0 : 0 < a := by linarith
  have htrans : ∀ t : ℝ,
      mellin (fun x : ℝ => (wt h x : ℂ)) ((a : ℂ) + (t : ℂ) * I) =
        ker h ((a : ℂ) + (t : ℂ) * I) := by
    intro t
    exact (hm h _ hh (by simpa using ha0)).2
  have hv : VerticalIntegrable (mellin (fun x : ℝ => (wt h x : ℂ))) a := by
    unfold VerticalIntegrable
    simp_rw [htrans]
    exact ker_int hd hh hh1 ha ha2
  have hi := mellinInv_mellin_eq a (fun x : ℝ => (wt h x : ℂ)) hx
    (hm h a hh (by simpa using ha0)).1 hv (wt_cont hx)
  rw [mellinInv] at hi
  simp_rw [htrans, smul_eq_mul, Complex.real_smul] at hi
  exact hi.symm

lemma cpow_scale {n y : ℝ} (hn : 0 < n) (hy : 0 < y) (s : ℂ) :
    ((n / y : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s / (n : ℂ) ^ s := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hn.le hy.le,
    Complex.cpow_neg, Complex.cpow_neg]
  simp [div_eq_mul_inv, mul_comm]

lemma phase_scale {n y : ℝ} (hn : 0 < n) (hy : 0 < y) (u : ℝ) (s : ℂ) :
    (n : ℂ) ^ ((u : ℂ) * I) * ((n / y : ℝ) : ℂ) ^ (-s) =
      (1 / (n : ℂ) ^ (s - (u : ℂ) * I)) * (y : ℂ) ^ s := by
  rw [cpow_scale hn hy, Complex.cpow_sub _ _ (by exact_mod_cast hn.ne')]
  field_simp

lemma phase_norm {n : ℝ} (hn : 0 < n) (u : ℝ) :
    ‖(n : ℂ) ^ ((u : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hn]
  simp

noncomputable def term (h a y u x t : ℝ) : ℂ :=
  (1 / (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I - (u : ℂ) * I)) *
    (y : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) *
      ker h ((a : ℂ) + (t : ℂ) * I)

lemma term_norm {h a y u x t : ℝ} (hy : 0 < y) (hx : 0 < x) :
    ‖term h a y u x t‖ = (1 / x ^ a * y ^ a) *
      ‖ker h ((a : ℂ) + (t : ℂ) * I)‖ := by
  unfold term
  rw [norm_mul, norm_mul, norm_div, norm_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

lemma term_cont {h a y u x : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hy : 0 < y) (hx : 0 < x) : Continuous (term h a y u x) := by
  unfold term
  apply Continuous.mul _ (ker_cont hh ha)
  apply Continuous.mul
  · apply Continuous.div continuous_const
    · apply Continuous.const_cpow (by fun_prop)
      exact Or.inl (by exact_mod_cast hx.ne')
    · intro t
      exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hx.ne'))
  · apply Continuous.const_cpow (by fun_prop)
    exact Or.inl (by exact_mod_cast hy.ne')

lemma term_int (hd : KernelDom) {h a y u x : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2)
    (hy : 0 < y) (hx : 0 < x) : Integrable (term h a y u x) := by
  apply ((ker_int hd hh hh1 ha ha2).norm.const_mul (1 / x ^ a * y ^ a)).mono'
    (term_cont hh (by linarith) hy hx).aestronglyMeasurable
  filter_upwards [] with t
  exact (term_norm hy hx).le

lemma term_norm_integral {h a y u x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    (∫ t : ℝ, ‖term h a y u x t‖) = (1 / x ^ a * y ^ a) *
      ∫ t : ℝ, ‖ker h ((a : ℂ) + (t : ℂ) * I)‖ := by
  simp_rw [term_norm hy hx]
  exact integral_const_mul _ _

lemma term_summable_integrals {h a y u : ℝ} (ha : 1 < a) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖term h a y u (n + 1) t‖) := by
  have hp : Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ a) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^a) 1).2
      (Real.summable_one_div_nat_rpow.mpr ha)
    simpa using this
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := by intro n; positivity
  simp_rw [term_norm_integral hy (hn _)]
  exact (hp.mul_right (y ^ a)).mul_right _

lemma term_tsum {h a y u t : ℝ} (ha : 1 < a) :
    (∑' n : ℕ, term h a y u (n + 1) t) =
      F h y u ((a : ℂ) + (t : ℂ) * I) := by
  unfold term F
  rw [tsum_mul_right, tsum_mul_right]
  congr 2
  symm
  convert zeta_eq_tsum_one_div_nat_add_one_cpow (s :=
    (a : ℂ) + (t : ℂ) * I - (u : ℂ) * I) (by simpa using ha) using 1 <;> simp

lemma single_inversion (hm : MellinW) (hd : KernelDom) {h a y u x : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2)
    (hy : 0 < y) (hx : 0 < x) :
    (x : ℂ) ^ ((u : ℂ) * I) * (wt h (x / y) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, term h a y u x t := by
  rw [wt_inversion hm hd hh hh1 ha ha2 (div_pos hx hy)]
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  dsimp [term]
  rw [← mul_assoc, phase_scale hx hy u]

lemma wt_vanish {h x : ℝ} (hh : 0 < h) (hx : 1 + h ≤ x) : wt h x = 0 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  simp [wt, hx0, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr hx1)]

lemma smo_eq_tsum {h y u : ℝ} (hh : 0 < h) (hy : 0 < y) :
    smo h y u = ∑' n : ℕ, ((n + 1 : ℝ) : ℂ) ^ ((u : ℂ) * I) *
      (wt h ((n + 1 : ℝ) / y) : ℂ) := by
  rw [tsum_eq_sum (s := Finset.range ⌊(1 + h) * y⌋₊)]
  · unfold smo
    symm
    convert Finset.sum_Ico_add' (fun n : ℕ => (n : ℂ) ^ ((u : ℂ) * I) *
      (wt h ((n : ℝ) / y) : ℂ)) 0 ⌊(1 + h) * y⌋₊ 1 using 1 <;>
      simp [Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc]
  · intro n hn
    have hfloor : ⌊(1 + h) * y⌋₊ < n + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    have hb : (1 + h) * y < (n + 1 : ℝ) := by
      exact_mod_cast (Nat.floor_lt (show 0 ≤ (1 + h) * y by positivity)).1 hfloor
    have hz : wt h ((n + 1 : ℝ) / y) = 0 :=
      wt_vanish hh ((le_div_iff₀ hy).mpr hb.le)
    simp [hz]

theorem main (hm : MellinW) (hd : KernelDom) : ExactSmoothed := by
  intro a h y u ha ha2 hh hh1 hy
  have ha34 : (3 : ℝ)/4 ≤ a := by linarith
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := by intro n; positivity
  rw [smo_eq_tsum hh hy]
  simp_rw [single_inversion hm hd hh hh1 ha34 ha2 hy (hn _)]
  rw [tsum_mul_left]
  congr 1
  rw [integral_tsum_of_summable_integral_norm
    (fun n => term_int hd hh hh1 ha34 ha2 hy (hn n))
    (term_summable_integrals ha hy)]
  apply integral_congr_ae
  filter_upwards [] with t
  exact term_tsum ha

end Exact697

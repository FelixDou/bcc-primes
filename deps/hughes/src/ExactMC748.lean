import MsChain

/-!
# unit: ExactMC (n55, the paper line 863) through the gate, from MellinW (n53) and KernelDom (n54)

The exact smoothed Perron identity for `a_n = μ(n) χ(n) n^{-it}`:
`smo χ t h y = (1/2π) ∫_ℝ L(α + iv + it, χ)⁻¹ y^{α+iv} W_h(α+iv) dv` for `1 < α ≤ 2`, `0 < h ≤ 1`, `y > 0`.

The proof is the local probe n37 (`Probe716.exact_mc`), re-namespaced onto the frozen objects of
`MsCore` (`wt`, `ker`, `mc`, `smo`, `invL`, `FG`) and the frozen statements `MellinW`, `KernelDom` of `MsChain`.
Nothing of `MsDefs`, `MsPlan`, `MsCore`, `MsChain` is redefined. Steps: Mellin inversion of `w_h` on `Re s = a`
(`mellinInv_mellin_eq`, integrable by `KernelDom`), one term at a time; the interchange of `∑_n` and `∫_ℝ`
(`integral_tsum_of_summable_integral_norm`, dominated by `∑ n^{-a}` times `∫ |W_h|`); and
`LSeries (μ χ n^{-it}) s = L(s + it, χ)⁻¹` for `Re s > 1` (`DirichletCharacter.LSeries.mul_mu_eq_one`).
-/

open MeasureTheory Complex Filter Set
open scoped Topology

namespace ExactMC748

open ArcsMSCore ArcsMSChain

/-! ## Coefficients -/

lemma mc_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖mc χ t n‖ ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  have h3 : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn']
    simp
  unfold mc
  rw [norm_mul, norm_mul, h3, mul_one]
  calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ n‖ ≤ 1 * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

/-- `LSeries (μ χ n^{-it}) s = L(s + it, χ)⁻¹` for `Re s > 1`. -/
lemma mc_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (mc χ t) s = (DirichletCharacter.LFunction χ (s + (t : ℂ) * I))⁻¹ := by
  have hs' : 1 < (s + (t : ℂ) * I).re := by simpa using hs
  have hcongr : LSeries (mc χ t) s =
      LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)))
        (s + (t : ℂ) * I) := by
    unfold LSeries
    congr 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      unfold mc
      rw [Complex.cpow_add _ _ hn0, Complex.cpow_neg]
      simp only [Pi.mul_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  have key := DirichletCharacter.LSeries.mul_mu_eq_one χ hs'
  rw [hcongr, DirichletCharacter.LFunction_eq_LSeries χ hs']
  exact eq_inv_of_mul_eq_one_right key

/-! ## Mellin inversion of the cutoff (as in ZetaSum, ExactSmoothed697) -/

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
  unfold ArcsMSCore.ker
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
  convert hd h a t hh hh1 ha ha2 using 1 <;>
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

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

lemma wt_vanish {h x : ℝ} (hh : 0 < h) (hx : 1 + h ≤ x) : wt h x = 0 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  simp [wt, hx0, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr hx1)]

/-! ## (A) The interchange for `μ χ n^{-it}` -/

/-- The `n`-th term (index `n + 1`) of the interchanged integrand. -/
noncomputable def term {q : ℕ} (χ : DirichletCharacter ℂ q) (t h a y : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  mc χ t (n + 1) * (1 / ((n + 1 : ℕ) : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)) *
    (y : ℂ) ^ ((a : ℂ) + (v : ℂ) * I) * ker h ((a : ℂ) + (v : ℂ) * I)

lemma term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ} (hy : 0 < y)
    (n : ℕ) (v : ℝ) :
    ‖term χ t h a y n v‖ ≤ (1 / ((n : ℝ) + 1) ^ a * y ^ a) *
      ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold term
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_one]
  have e1 : ‖((n + 1 : ℕ) : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)‖ = ((n : ℝ) + 1) ^ a := by
    rw [show ((n + 1 : ℕ) : ℂ) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have e2 : ‖(y : ℂ) ^ ((a : ℂ) + (v : ℂ) * I)‖ = y ^ a := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  rw [e1, e2]
  have hm := mc_norm_le χ t (Nat.succ_ne_zero n)
  have hk := norm_nonneg (ker h ((a : ℂ) + (v : ℂ) * I))
  have hp : 0 ≤ 1 / ((n : ℝ) + 1) ^ a := by positivity
  have hyp : 0 ≤ y ^ a := by positivity
  calc ‖mc χ t (n + 1)‖ * (1 / ((n : ℝ) + 1) ^ a) * y ^ a * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖
      ≤ 1 * (1 / ((n : ℝ) + 1) ^ a) * y ^ a * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by gcongr
    _ = (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by ring

lemma term_cont {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ} (hh : 0 < h)
    (ha : 0 < a) (hy : 0 < y) (n : ℕ) : Continuous (term χ t h a y n) := by
  unfold term
  apply Continuous.mul _ (ker_cont hh ha)
  apply Continuous.mul
  · apply Continuous.mul continuous_const
    apply Continuous.div continuous_const
    · apply Continuous.const_cpow (by fun_prop)
      exact Or.inl (by exact_mod_cast Nat.succ_ne_zero n)
    · intro v
      exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))
  · apply Continuous.const_cpow (by fun_prop)
    exact Or.inl (by exact_mod_cast hy.ne')

lemma term_int (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hy : 0 < y) (n : ℕ) :
    Integrable (term χ t h a y n) := by
  apply ((ker_int hd hh hh1 ha ha2).norm.const_mul (1 / ((n : ℝ) + 1) ^ a * y ^ a)).mono'
    (term_cont χ t hh (by linarith) hy n).aestronglyMeasurable
  filter_upwards [] with v
  exact term_norm_le χ t hy n v

lemma term_summable (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (ha : 1 < a) (ha2 : a ≤ 2) (hh : 0 < h) (hh1 : h ≤ 1) (hy : 0 < y) :
    Summable (fun n : ℕ => ∫ v : ℝ, ‖term χ t h a y n v‖) := by
  have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ a) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ a) 1).2
      (Real.summable_one_div_nat_rpow.mpr ha)
    simpa using this
  have hK := (ker_int hd hh hh1 (by linarith : (3 : ℝ) / 4 ≤ a) ha2).norm
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun v => norm_nonneg _))
    (fun n => ?_) ((hp.mul_right (y ^ a)).mul_right
      (∫ v : ℝ, ‖ker h ((a : ℂ) + (v : ℂ) * I)‖))
  calc ∫ v : ℝ, ‖term χ t h a y n v‖
      ≤ ∫ v : ℝ, (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun v => norm_nonneg _)) (hK.const_mul _)
        exact ae_of_all _ (fun v => term_norm_le χ t hy n v)
    _ = (1 / ((n : ℝ) + 1) ^ a * y ^ a) * ∫ v : ℝ, ‖ker h ((a : ℂ) + (v : ℂ) * I)‖ :=
        integral_const_mul _ _

lemma term_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {h a y : ℝ}
    (ha : 1 < a) (v : ℝ) :
    (∑' n : ℕ, term χ t h a y n v) = FG (invL χ t) h y ((a : ℂ) + (v : ℂ) * I) := by
  have hs : 1 < ((a : ℂ) + (v : ℂ) * I).re := by simpa using ha
  unfold term FG invL
  rw [tsum_mul_right, tsum_mul_right, ← mc_LSeries χ t hs]
  congr 2
  have hsum : LSeriesSummable (mc χ t) ((a : ℂ) + (v : ℂ) * I) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => mc_norm_le χ t hn) hs
  rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  congr 1
  ext n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  ring

lemma single_inversion (hm : MellinW) (hd : KernelDom) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {h a y : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : 3/4 ≤ a) (ha2 : a ≤ 2) (hy : 0 < y)
    (n : ℕ) :
    mc χ t (n + 1) * (wt h (((n + 1 : ℕ) : ℝ) / y) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, term χ t h a y n v := by
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [wt_inversion hm hd hh hh1 ha ha2 (div_pos hx hy)]
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  unfold term
  rw [cpow_scale hx hy]
  push_cast
  ring

lemma smo_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h)
    (hy : 0 < y) :
    smo χ t h y = ∑' n : ℕ, mc χ t (n + 1) * (wt h (((n + 1 : ℕ) : ℝ) / y) : ℂ) := by
  rw [tsum_eq_sum (s := Finset.range ⌊(1 + h) * y⌋₊)]
  · unfold smo
    symm
    convert Finset.sum_Ico_add' (fun n : ℕ => mc χ t n *
      (wt h ((n : ℝ) / y) : ℂ)) 0 ⌊(1 + h) * y⌋₊ 1 using 1 <;>
      simp [Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc]
  · intro n hn
    have hfloor : ⌊(1 + h) * y⌋₊ < n + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    have hb : (1 + h) * y < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.floor_lt (show 0 ≤ (1 + h) * y by positivity)).1 hfloor
    have hz : wt h (((n + 1 : ℕ) : ℝ) / y) = 0 :=
      wt_vanish hh ((le_div_iff₀ hy).mpr hb.le)
    rw [hz, Complex.ofReal_zero, mul_zero]

/-- **(A)** The exact smoothed Perron identity for `μ(n) χ(n) n^{-it}`. -/
theorem exact_mc (hm : MellinW) (hd : KernelDom) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t a h y : ℝ) (ha : 1 < a) (ha2 : a ≤ 2) (hh : 0 < h) (hh1 : h ≤ 1) (hy : 0 < y) :
    smo χ t h y = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, FG (invL χ t) h y ((a : ℂ) + (v : ℂ) * I) := by
  have ha34 : (3 : ℝ) / 4 ≤ a := by linarith
  rw [smo_eq_tsum χ t hh hy]
  simp_rw [single_inversion hm hd χ t hh hh1 ha34 ha2 hy]
  rw [tsum_mul_left]
  congr 1
  rw [integral_tsum_of_summable_integral_norm
    (fun n => term_int hd χ t hh hh1 ha34 ha2 hy n)
    (term_summable hd χ t ha ha2 hh hh1 hy)]
  apply integral_congr_ae
  filter_upwards [] with v
  exact term_tsum χ t ha v

/-- **ExactMC** (n55) from `MellinW` (n53) and `KernelDom` (n54). -/
theorem main (hm : MellinW) (hd : KernelDom) : ExactMC := by
  intro q _ χ t a h y ha ha2 hh hh1 hy
  exact exact_mc hm hd χ t a h y ha ha2 hh hh1 hy

end ExactMC748

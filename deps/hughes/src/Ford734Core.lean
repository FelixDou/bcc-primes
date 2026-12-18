import MsPins
import MsPlan

set_option maxHeartbeats 800000

namespace Ford734
open Complex Filter Topology Finset MeasureTheory

lemma shift_term_bound {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖((n : ℂ) + u) ^ (-s) - (n : ℂ) ^ (-s)‖ ≤
      ‖s‖ * (n : ℝ) ^ (-2 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    norm_num [this] at hs
  have hd : ∀ x ∈ Set.Icc (n : ℝ) (n + u),
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
        ((-s) * (x : ℂ) ^ (-s - 1)) (Set.Icc (n : ℝ) (n + u)) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le hnp hx.1)) hs0).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ico (n : ℝ) (n + u),
      ‖(-s) * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-2 : ℝ) := by
    intro x hx
    have hxp : 0 < x := lt_of_lt_of_le hnp hx.1
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hxp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    calc x ^ (-s - 1).re ≤ (n : ℝ) ^ (-s - 1).re :=
          Real.rpow_le_rpow_of_nonpos hnp hx.1 (by simp; linarith)
      _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by simp; linarith)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (n + u)
    (show (n : ℝ) + u ∈ Set.Icc (n : ℝ) (n + u) by constructor <;> linarith)
  simp only [Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) hu1)

lemma shift_term_head {u : ℝ} (hu : 0 ≤ u) {s : ℂ} (hs : 1 ≤ s.re)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖((n : ℂ) + u) ^ (-s) - (n : ℂ) ^ (-s)‖ ≤ 2 * (n : ℝ)⁻¹ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hp : 0 < (n : ℝ) + u := by linarith
  have ha : ‖((n : ℂ) + u) ^ (-s)‖ ≤ (n : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, norm_cpow_eq_rpow_re_of_pos hp,
      Complex.neg_re]
    calc ((n : ℝ) + u) ^ (-s.re) ≤ (n : ℝ) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos hnp (by linarith) (by linarith)
      _ ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one _
  have hb : ‖(n : ℂ) ^ (-s)‖ ≤ (n : ℝ)⁻¹ := by
    rw [norm_natCast_cpow_of_pos (by omega : 0 < n), Complex.neg_re]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -s.re ≤ -1)).trans_eq
      (Real.rpow_neg_one _)
  calc _ ≤ ‖((n : ℂ) + u) ^ (-s)‖ + ‖(n : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ ≤ (n : ℝ)⁻¹ + (n : ℝ)⁻¹ := add_le_add ha hb
    _ = _ := by ring

lemma pseries_tail (N : ℕ) (hN : 1 ≤ N) :
    ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ)⁻¹ := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have anti : AntitoneOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hNp hx) hxy (by norm_num)
  have hi : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hNp
  have h := anti.tsum_comp_add_le_integral N hi (fun x hx =>
    Real.rpow_nonneg (le_of_lt (lt_trans hNp hx)) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hNp] at h
  norm_num [Real.rpow_neg_one] at h ⊢
  exact h

lemma shift_sum_bound {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) {s : ℂ} (hs : 1 ≤ s.re)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖∑' n : ℕ, ((((n + 1 : ℕ) : ℂ) + u) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
      2 * (1 + Real.log N) + ‖s‖ * (N : ℝ)⁻¹ := by
  let f : ℕ → ℂ := fun n => (((n + 1 : ℕ) : ℂ) + u) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  have hp1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    (summable_nat_add_iff 1).mpr hp
  have hf_norm : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => shift_term_bound hu hu1 hs (by omega))
      (hp1.mul_left ‖s‖)
  have hf : Summable f := hf_norm.of_norm
  have hhead : ‖∑ n ∈ range N, f n‖ ≤ 2 * (1 + Real.log N) := by
    calc _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range N, 2 * (((n + 1 : ℕ) : ℝ))⁻¹ :=
          Finset.sum_le_sum fun n _ => shift_term_head hu hs (by omega)
      _ = 2 * (harmonic N : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          simp [harmonic]
      _ ≤ 2 * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by norm_num)
  have hpN : Summable (fun n : ℕ => ((n + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).mpr hp
  have htail : ‖∑' n : ℕ, f (n + N)‖ ≤ ‖s‖ * (N : ℝ)⁻¹ := by
    calc _ ≤ ∑' n : ℕ, ‖f (n + N)‖ :=
          norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr hf_norm)
      _ ≤ ∑' n : ℕ, ‖s‖ * ((n + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
          Summable.tsum_le_tsum (fun n => shift_term_bound hu hu1 hs (by omega))
            ((summable_nat_add_iff N).mpr hf_norm) (hpN.mul_left ‖s‖)
      _ = ‖s‖ * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := tsum_mul_left
      _ ≤ ‖s‖ * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (pseries_tail N hN) (norm_nonneg s)
  change ‖∑' n, f n‖ ≤ _
  rw [← hf.sum_add_tsum_nat_add N]
  exact (norm_add_le _ _).trans (add_le_add hhead htail)

end Ford734

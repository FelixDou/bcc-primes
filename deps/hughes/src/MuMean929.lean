import RoughPlan
open Finset Filter
namespace MuMean929

noncomputable def H (K : ℕ) : ℝ := ∑ n ∈ Icc 1 K, (1 : ℝ) / n
noncomputable def mean (s : ℕ → ℝ) (K : ℕ) : ℝ := ∑ n ∈ Icc 1 K, s (K / n) / n

lemma H_eq (K : ℕ) : H K = (harmonic K : ℝ) := by
  simp [H, harmonic_eq_sum_Icc]

lemma H_nonneg (K : ℕ) : 0 ≤ H K := by unfold H; positivity

lemma H_top : Tendsto H atTop atTop := by
  apply tendsto_atTop_mono (fun K => ?_) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [H_eq]
  simpa using log_le_harmonic_floor (K : ℝ) (by positivity)

lemma mean_error (s : ℕ → ℝ) (L B ε : ℝ) (Y K : ℕ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (hb : ∀ n, |s n - L| ≤ B) (hy : ∀ n, Y ≤ n → |s n - L| ≤ ε) :
    |mean s K - L * H K| ≤ ε * H K + B * Y := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have he : mean s K - L * H K = ∑ n ∈ Icc 1 K, (s (K / n) - L) / (n : ℝ) := by
    simp only [mean, H, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    ring
  rw [he]
  calc
    _ ≤ ∑ n ∈ Icc 1 K, |(s (K / n) - L) / (n : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 K, (ε / (n : ℝ) + B * Y / K) := by
      apply sum_le_sum
      intro n hn
      have hn1 := (mem_Icc.mp hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [abs_div, abs_of_pos hnpos]
      by_cases hY : Y ≤ K / n
      · exact (div_le_div_of_nonneg_right (hy _ hY) hnpos.le).trans (le_add_of_nonneg_right (by positivity))
      · have hKY : K < Y * n := by
          by_contra h
          apply hY
          exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have hr : (K : ℝ) ≤ (Y : ℝ) * n := by exact_mod_cast hKY.le
        have hd : B / (n : ℝ) ≤ B * Y / K := by
          apply (div_le_div_iff₀ hnpos hK0).2
          nlinarith [mul_le_mul_of_nonneg_left hr hB]
        exact (div_le_div_of_nonneg_right (hb _) hnpos.le).trans (hd.trans (le_add_of_nonneg_left (by positivity)))
    _ = ε * H K + B * Y := by
      rw [sum_add_distrib]
      have hs : (∑ n ∈ Icc 1 K, ε / (n : ℝ)) = ε * H K := by
        simp [H, mul_sum, div_eq_mul_inv]
      rw [hs]
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp

lemma identify (s : ℕ → ℝ) (L a C : ℝ) (hs : Tendsto s atTop (nhds L))
    (hc : ∀ K : ℕ, 3 ≤ K → |mean s K - a * H K| ≤ C) : L = a := by
  by_contra hne
  have he : 0 < |L - a| / 2 := by positivity
  obtain ⟨B, hb⟩ := ((hs.sub_const L).abs).bddAbove_range
  have hb' (n : ℕ) : |s n - L| ≤ B := hb (Set.mem_range_self n)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb' 0)
  obtain ⟨Y, hY⟩ := (Metric.tendsto_atTop.1 hs) (|L - a| / 2) he
  have hsmall (n : ℕ) (hn : Y ≤ n) : |s n - L| ≤ |L-a|/2 := by
    simpa [Real.dist_eq] using (hY n hn).le
  have hupper (K : ℕ) (hK : 3 ≤ K) : (|L-a|/2) * H K ≤ C + B * Y := by
    have h1 := mean_error s L B (|L-a|/2) Y K hB he.le (by omega) hb' hsmall
    have h2 := hc K hK
    have h3 := abs_sub_le (L * H K) (mean s K) (a * H K)
    rw [← sub_mul, abs_mul, abs_of_nonneg (H_nonneg K)] at h3
    rw [abs_sub_comm (L * H K)] at h3
    linarith
  have ht : Tendsto (fun K => (|L-a|/2) * H K) atTop atTop := H_top.const_mul_atTop he
  obtain ⟨K, hK, hlarge⟩ := (eventually_ge_atTop 3).and (ht.eventually (eventually_gt_atTop (C + B * Y))) |>.exists
  linarith [hupper K hK]
end MuMean929

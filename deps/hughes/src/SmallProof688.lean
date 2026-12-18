import SmallAnalytic688

open Set MeasureTheory
open scoped Interval

namespace ZsSmall688

lemma full_cells (u : ℝ) {N : ℝ} (hN : 0 < N) {m M : ℕ}
    (hm : N ≤ (m : ℝ)) (hmM : m ≤ M) :
    ‖(∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x‖ ≤
      ((M : ℝ) - m) * (|u| / N) := by
  have hint : ∀ n ∈ Finset.Ico m M,
      IntervalIntegrable (phase u) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn0 : 0 < (n : ℝ) := hN.trans_le (hm.trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1))
    exact integrable_phase u hn0 (by exact_mod_cast (Nat.le_succ n))
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun n : ℕ => (n : ℝ)) (f := phase u) (μ := volume) hmM
        (fun n hn => hint n (Finset.mem_Ico.mpr hn)),
    ← Finset.sum_sub_distrib]
  calc
    ‖∑ n ∈ Finset.Ico m M, (phase u n - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), phase u x)‖ ≤
        ∑ n ∈ Finset.Ico m M, ‖phase u n - ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), phase u x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico m M, |u| / N := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN : N ≤ (n : ℝ) := hm.trans (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
      simpa only [Nat.cast_add, Nat.cast_one] using cell_error u hN hnN
    _ = ((M : ℝ) - m) * (|u| / N) := by
      simp [Nat.cast_sub hmM]

theorem comparison (N u a b : ℝ) (hN : 0 < N) (hNa : N ≤ a) (hab : a ≤ b)
    (hbN : b ≤ 2 * N) :
    ‖(∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, phase u n) - ∫ x in a..b, phase u x‖ ≤ 3 + |u| := by
  have ha : 0 < a := hN.trans_le hNa
  have hb : 0 < b := ha.trans_le hab
  let m : ℕ := ⌈a⌉₊
  let M : ℕ := ⌊b⌋₊
  have ham : a ≤ (m : ℝ) := Nat.le_ceil a
  have hmb : (M : ℝ) ≤ b := Nat.floor_le hb.le
  have hma : (m : ℝ) < a + 1 := Nat.ceil_lt_add_one ha.le
  have hbM : b < (M : ℝ) + 1 := Nat.lt_floor_add_one b
  change ‖(∑ n ∈ Finset.Icc m M, phase u n) - ∫ x in a..b, phase u x‖ ≤ _
  by_cases hmM : m ≤ M
  · have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hm0 : 0 < (m : ℝ) := ha.trans_le ham
    have hM0 : 0 < (M : ℝ) := hm0.trans_le hmM'
    have h1 := integrable_phase u ha ham
    have h2 := integrable_phase u hm0 hmM'
    have h3 := integrable_phase u hM0 hmb
    have hdecomp : (∫ x in a..b, phase u x) =
        (∫ x in a..(m : ℝ), phase u x) +
        (∫ x in (m : ℝ)..(M : ℝ), phase u x) +
        (∫ x in (M : ℝ)..b, phase u x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
        intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
    have hsum : (∑ n ∈ Finset.Icc m M, phase u n) =
        (∑ n ∈ Finset.Ico m M, phase u n) + phase u M :=
      (Finset.sum_Ico_add_eq_sum_Icc hmM).symm
    have herror := full_cells u hN (hNa.trans ham) hmM
    have hlen : (M : ℝ) - m ≤ N := by linarith
    have hcell : ‖(∑ n ∈ Finset.Ico m M, phase u n) -
        ∫ x in (m : ℝ)..(M : ℝ), phase u x‖ ≤ |u| := by
      calc
        _ ≤ ((M : ℝ) - m) * (|u| / N) := herror
        _ ≤ N * (|u| / N) := mul_le_mul_of_nonneg_right hlen (div_nonneg (abs_nonneg u) hN.le)
        _ = |u| := by field_simp
    have hleft : ‖∫ x in a..(m : ℝ), phase u x‖ ≤ 1 :=
      (norm_integral_phase u ha ham).trans (by linarith)
    have hright : ‖∫ x in (M : ℝ)..b, phase u x‖ ≤ 1 :=
      (norm_integral_phase u hM0 hmb).trans (by linarith)
    rw [hsum, hdecomp]
    have halg : (∑ n ∈ Finset.Ico m M, phase u n) + phase u M -
        ((∫ x in a..(m : ℝ), phase u x) +
        (∫ x in (m : ℝ)..(M : ℝ), phase u x) +
        (∫ x in (M : ℝ)..b, phase u x)) =
        ((∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x) +
        phase u M - (∫ x in a..(m : ℝ), phase u x) - (∫ x in (M : ℝ)..b, phase u x) := by ring
    rw [halg]
    calc
      _ ≤ ‖((∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x) +
            phase u M - (∫ x in a..(m : ℝ), phase u x)‖ + ‖∫ x in (M : ℝ)..b, phase u x‖ :=
        norm_sub_le _ _
      _ ≤ (‖((∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x) +
            phase u M‖ + ‖∫ x in a..(m : ℝ), phase u x‖) + ‖∫ x in (M : ℝ)..b, phase u x‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖(∑ n ∈ Finset.Ico m M, phase u n) - ∫ x in (m : ℝ)..(M : ℝ), phase u x‖ +
            ‖phase u M‖) + ‖∫ x in a..(m : ℝ), phase u x‖) + ‖∫ x in (M : ℝ)..b, phase u x‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ 3 + |u| := by
        rw [norm_phase u hM0]
        linarith [abs_nonneg u]
  · have hMm : M < m := Nat.lt_of_not_ge hmM
    have hbm : b < (m : ℝ) := Nat.lt_of_floor_lt hMm
    have hlen : b - a ≤ 1 := by linarith
    rw [Finset.Icc_eq_empty_of_lt hMm, Finset.sum_empty, zero_sub, norm_neg]
    exact (norm_integral_phase u ha hab).trans (by linarith [abs_nonneg u])

theorem small : ArcsZSPlan.Small := by
  intro N u a b hN hNa hab hbN
  change ‖(∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, phase u n) - ∫ x in a..b, phase u x‖ ≤ _
  exact (comparison N u a b hN hNa hab hbN).trans (by linarith [abs_nonneg u])


end ZsSmall688

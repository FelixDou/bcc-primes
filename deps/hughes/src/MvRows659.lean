import MvPlan
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace MV659Rows
open scoped BigOperators

theorem harmonic_bound (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k) ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, one_div] using harmonic_le_one_add_log N

theorem ordered_gap (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    1 / Real.log (y / x) ≤ y / (y - x) := by
  have hy : 0 < y := hx.trans hxy
  have hr : 1 < y / x := (lt_div_iff₀ hx).2 (by simpa using hxy)
  have hl : 0 < Real.log (y / x) := Real.log_pos hr
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div] at h
  apply (div_le_div_iff₀ hl (sub_pos.mpr hxy)).2
  have hh := mul_le_mul_of_nonneg_left h (le_of_lt hy)
  field_simp [ne_of_gt hy] at hh
  nlinarith

theorem capped_gap (N n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnN : n ≤ N) (hmN : m ≤ N) (hne : n ≠ m) :
    1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤
      (N : ℝ) / |(n : ℝ) - (m : ℝ)| := by
  have hp (u v : ℕ) (hu : 1 ≤ u) (huv : u < v) (hvN : v ≤ N) :
      1 / |Real.log (v : ℝ) - Real.log (u : ℝ)| ≤ (N : ℝ) / |(v : ℝ) - u| := by
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have huvR : (u : ℝ) < v := by exact_mod_cast huv
    have hv0 := hu0.trans huvR
    have hg := ordered_gap (u : ℝ) (v : ℝ) hu0 huvR
    rw [Real.log_div (ne_of_gt hv0) (ne_of_gt hu0)] at hg
    rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hu0 huvR)), abs_of_pos (sub_pos.mpr huvR)]
    exact hg.trans (div_le_div_of_nonneg_right (by exact_mod_cast hvN) (sub_nonneg.mpr huvR.le))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [abs_sub_comm] using hp n m hn hlt hmN
  · exact hp m n hm hgt hnN

theorem distance_row (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (∑ m ∈ (Finset.Icc 1 N).erase n, (1 : ℝ) / |(n : ℝ) - m|) ≤
      2 * (1 + Real.log (N : ℝ)) := by
  let s := (Finset.Icc 1 N).erase n
  let f := fun m : ℕ => (1 : ℝ) / |(n : ℝ) - m|
  let H := ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k
  have hnN := (Finset.mem_Icc.mp hn).2
  have hleft : (∑ m ∈ s.filter (fun m => m < n), f m) ≤ H := by
    apply Finset.sum_le_sum_of_injOn (fun m => n - m)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change n - a = n - b at hab
      omega
    · intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hm' := (Finset.mem_filter.mp hm).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      have hmR : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      dsimp [f]
      rw [Nat.cast_sub (by omega : m ≤ n), abs_of_nonneg (sub_nonneg.mpr hmR)]
    · intro k hk hnot
      exact one_div_nonneg.mpr (Nat.cast_nonneg k)
  have hright : (∑ m ∈ s.filter (fun m => ¬m < n), f m) ≤ H := by
    apply Finset.sum_le_sum_of_injOn (fun m => m - n)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change a - n = b - n at hab
      omega
    · intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hm, hmn⟩ := Finset.mem_filter.mp hm
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
      have hmN := (Finset.mem_Icc.mp hm).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm
      have hmn := (Finset.mem_filter.mp hm).2
      have hmR : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
      dsimp [f]
      rw [Nat.cast_sub (by omega : n ≤ m), abs_of_nonpos (sub_nonpos.mpr hmR), neg_sub]
    · intro k hk hnot
      exact one_div_nonneg.mpr (Nat.cast_nonneg k)
  have hH : H ≤ 1 + Real.log (N : ℝ) := harmonic_bound N
  calc
    _ = (∑ m ∈ s.filter (fun m => m < n), f m) + (∑ m ∈ s.filter (fun m => ¬m < n), f m) :=
      (Finset.sum_filter_add_sum_filter_not s (fun m => m < n) f).symm
    _ ≤ H + H := add_le_add hleft hright
    _ ≤ _ := by linarith

theorem off_diagonal : ArcsMVPlan.OffDiag := by
  intro N n hn
  have h : (∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) ≤
      (N : ℝ) * ∑ m ∈ (Finset.Icc 1 N).erase n, (1 : ℝ) / |(n : ℝ) - m| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨hmn, hm⟩ := Finset.mem_erase.mp hm
    simpa only [mul_one_div] using capped_gap N n m
      (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1
      (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hm).2 (Ne.symm hmn)
  calc
    _ ≤ _ := h
    _ ≤ (N : ℝ) * (2 * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (distance_row N n hn) (Nat.cast_nonneg N)
    _ = _ := by ring

end MV659Rows

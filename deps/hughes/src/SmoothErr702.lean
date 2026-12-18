import ZsRoute

namespace SmoothErr702

open ArcsZSRoute Complex

lemma weight_one {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (hx1 : x ≤ 1) :
    wt h x = 1 := by
  rw [wt, if_pos hx, max_eq_left (by linarith : 0 ≤ 1 + h - x),
    max_eq_left (by linarith : 0 ≤ 1 - x)]
  have he : 1 + h - x - (1 - x) = h := by ring
  rw [he, div_self hh.ne']

lemma weight_bounds {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ wt h x ∧ wt h x ≤ 1 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · rw [weight_one hh hx hx1]
      exact ⟨by norm_num, le_rfl⟩
    · rw [wt, if_pos hx, max_eq_right (by linarith : 1 - x ≤ 0), sub_zero]
      exact ⟨div_nonneg (le_max_right _ _) hh.le,
        (div_le_one hh).2 (max_le (by linarith) hh.le)⟩
  · simp [wt, hx]

lemma phase_norm {n : ℕ} (hn : 0 < n) (u : ℝ) :
    ‖(n : ℂ) ^ ((u : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

lemma floor_order {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ⌊y⌋₊ ≤ ⌊(1 + h) * y⌋₊ :=
  Nat.floor_mono (by nlinarith)

lemma floor_tail_bound {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) < h * y + 1 := by
  rw [Nat.cast_sub (floor_order hh hy)]
  have hu := Nat.floor_le (by positivity : 0 ≤ (1 + h) * y)
  have hl := Nat.lt_floor_add_one y
  nlinarith

lemma prefix_cancel {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (u : ℝ) :
    smo h y u = pre y u +
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊,
        (n : ℂ) ^ ((u : ℂ) * I) * (wt h ((n : ℝ) / y) : ℂ) := by
  have hfloor := floor_order hh.le hy.le
  have hset : Finset.Icc 1 ⌊(1 + h) * y⌋₊ =
      Finset.Icc 1 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdis : Disjoint (Finset.Icc 1 ⌊y⌋₊)
      (Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn hm
    omega
  unfold smo
  rw [hset, Finset.sum_union hdis]
  congr 1
  unfold pre
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hny' : (n : ℝ) ≤ y := (Nat.cast_le.mpr hny).trans (Nat.floor_le hy.le)
  rw [weight_one hh (div_pos hn0 hy) ((div_le_one hy).2 hny')]
  simp

/-- Exact cardinality bound, before replacing floors by real lengths. -/
theorem smoothErr_floor {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (u : ℝ) :
    ‖pre y u - smo h y u‖ ≤ ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by
  rw [prefix_cancel hh hy u, sub_add_cancel_left, norm_neg]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊,
        ‖(n : ℂ) ^ ((u : ℂ) * I) * (wt h ((n : ℝ) / y) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
      have hw := weight_bounds hh ((n : ℝ) / y)
      rw [norm_mul, phase_norm hn0 u, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hw.1]
      exact hw.2
    _ = ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by simp

/-- The real-length estimate is in fact strict. -/
theorem smoothErr_strict {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (u : ℝ) :
    ‖pre y u - smo h y u‖ < h * y + 1 :=
  (smoothErr_floor hh hy u).trans_lt (floor_tail_bound hh.le hy.le)

theorem main : ArcsZSRoute.SmoothErr := by
  intro h y u hh hy
  exact (smoothErr_strict hh hy u).le


end SmoothErr702

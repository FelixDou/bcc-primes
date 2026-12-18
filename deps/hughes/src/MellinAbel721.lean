import MsTargets

namespace MellinWork721
open Finset Complex

/-- Finite Abel bound. The prefix assumption includes the full sum. -/
theorem norm_sum_smul_le (w : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (hprefix : ∀ k ≤ n, ‖∑ i ∈ range k, c i‖ ≤ M) :
    ‖∑ i ∈ range n, w i • c i‖ ≤ 2 * M * w (n - 1) := by
  cases n with
  | zero => simpa using mul_nonneg (mul_nonneg (by norm_num) hM) (hw 0)
  | succ n =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have hstep : ∀ i, 0 ≤ w (i + 1) - w i :=
      fun i => sub_nonneg.mpr (hmono (Nat.le_succ i))
    calc
      ‖w n • (∑ i ∈ range (n + 1), c i) -
          ∑ i ∈ range n, (w (i + 1) - w i) • ∑ j ∈ range (i + 1), c j‖
        ≤ ‖w n • (∑ i ∈ range (n + 1), c i)‖ +
            ∑ i ∈ range n, ‖(w (i + 1) - w i) • ∑ j ∈ range (i + 1), c j‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ w n * M + ∑ i ∈ range n, (w (i + 1) - w i) * M := by
          apply add_le_add
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
            exact mul_le_mul_of_nonneg_left (hprefix (n + 1) le_rfl) (hw n)
          · apply sum_le_sum
            intro i hi
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hstep i)]
            exact mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
              have := mem_range.mp hi
              omega)) (hstep i)
      _ = w n * M + (w n - w 0) * M := by
          rw [← sum_mul, sum_range_sub]
      _ ≤ 2 * M * w n := by nlinarith [mul_nonneg (hw 0) hM]

/-- Abel bound on any natural interval, including an empty one. -/
theorem norm_sum_Icc_smul_le (w : ℕ → ℝ) (c : ℕ → ℂ) (m n : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (hprefix : ∀ k, m ≤ k → k ≤ n → ‖∑ i ∈ Icc m k, c i‖ ≤ M) :
    ‖∑ i ∈ Icc m n, w i • c i‖ ≤ 2 * M * w n := by
  by_cases hmn : m ≤ n
  · have hset : ∀ k, Icc m k = Ico m (k + 1) := by
      intro k
      ext i
      simp only [mem_Icc, mem_Ico]
      omega
    rw [hset n, sum_Ico_eq_sum_range]
    have hp : ∀ k ≤ n + 1 - m, ‖∑ i ∈ range k, c (m + i)‖ ≤ M := by
      intro k hk
      cases k with
      | zero => simpa using hM
      | succ k =>
        have hk' : m + k ≤ n := by omega
        have heq : ∑ i ∈ range (k + 1), c (m + i) = ∑ i ∈ Icc m (m + k), c i := by
          rw [hset, sum_Ico_eq_sum_range]
          have hlen : m + k + 1 - m = k + 1 := by omega
          rw [hlen]
        rw [heq]
        exact hprefix (m + k) (by omega) hk'
    have h := norm_sum_smul_le (fun i => w (m + i)) (fun i => c (m + i))
      (n + 1 - m) M hM (fun i => hw (m + i))
      (fun i j hij => hmono (Nat.add_le_add_left hij m)) hp
    have hind : m + (n + 1 - m - 1) = n := by omega
    simpa only [hind] using h
  · rw [Icc_eq_empty_of_lt (Nat.lt_of_not_ge hmn), sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM) (hw n)

/-- Removing a square-root weight needs no derivative of the twist. -/
theorem norm_sum_Icc_sqrt_mul_le (c : ℕ → ℂ) (m n : ℕ) (M H : ℝ)
    (hM : 0 ≤ M) (hn : (n : ℝ) ≤ 2 * H)
    (hprefix : ∀ k, m ≤ k → k ≤ n → ‖∑ i ∈ Icc m k, c i‖ ≤ M) :
    ‖∑ i ∈ Icc m n, (Real.sqrt i : ℂ) * c i‖ ≤ 2 * M * Real.sqrt (2 * H) := by
  have heq : ∑ i ∈ Icc m n, (Real.sqrt i : ℂ) * c i =
      ∑ i ∈ Icc m n, Real.sqrt i • c i := by simp only [Complex.real_smul]
  rw [heq]
  exact (norm_sum_Icc_smul_le (fun i => Real.sqrt i) c m n M hM
    (fun i => Real.sqrt_nonneg i)
    (fun i j hij => Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)) hprefix).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn)
        (mul_nonneg (by norm_num) hM))

end MellinWork721

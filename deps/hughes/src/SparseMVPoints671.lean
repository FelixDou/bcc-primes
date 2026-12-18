import MvTargets

namespace SparseMV671
open Finset ArcsMV

/-- Half-open integer intervals of the same parity give spacing strictly greater than one. -/
theorem parity_separated (n m : ℤ) (t s : ℝ)
    (hnt : (n : ℝ) ≤ t) (htn : t < (n : ℝ) + 1)
    (hms : (m : ℝ) ≤ s) (hsm : s < (m : ℝ) + 1)
    (hne : n ≠ m) (hpar : n % 2 = m % 2) : 1 < |t - s| := by
  have hd : 2 ≤ n - m ∨ 2 ≤ m - n := by omega
  rcases hd with hd | hd
  · have hd' : (2 : ℝ) ≤ (n : ℝ) - m := by exact_mod_cast hd
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hd' : (2 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast hd
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Apply the frozen point estimate to an arbitrary one-parity subset. -/
theorem parity_sum_bound (hMV : MVpts) (N : ℕ) (a : ℕ → ℂ)
    (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ) (τ : ℤ → ℝ)
    (hτ : ∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n < (n : ℝ) + 1 ∧ |τ n| ≤ Y)
    (hpar : ∀ n ∈ S, ∀ m ∈ S, n % 2 = m % 2) :
    ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 ≤
      (2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        (1 + 2 * Real.log (N : ℝ)) * ∑ k ∈ Icc 1 N, ‖a k‖ ^ 2 := by
  classical
  have hinj : Set.InjOn τ S := by
    intro n hn m hm heq
    by_contra hne
    have ht := parity_separated n m (τ n) (τ m) (hτ n hn).1 (hτ n hn).2.1
      (hτ m hm).1 (hτ m hm).2.1 hne (hpar n hn m hm)
    rw [heq, sub_self, abs_zero] at ht
    linarith
  rw [← sum_image (f := fun t => ‖dpoly N a t‖ ^ 2) hinj]
  apply hMV N a (-Y) (2 * Y) (S.image τ) (by linarith)
  · intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.1 ht
    have hnY := abs_le.1 (hτ n hn).2.2
    constructor <;> linarith
  · intro t ht s hs hne
    obtain ⟨n, hn, rfl⟩ := mem_image.1 ht
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
    have hnm : n ≠ m := fun h => hne (congrArg τ h)
    exact (parity_separated n m _ _ (hτ n hn).1 (hτ n hn).2.1
      (hτ m hm).1 (hτ m hm).2.1 hnm (hpar n hn m hm)).le

/-- The two parity classes account for all integer witnesses, including negative indices. -/
theorem all_points_bound (hMV : MVpts) (N : ℕ) (a : ℕ → ℂ)
    (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ) (τ : ℤ → ℝ)
    (hτ : ∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n < (n : ℝ) + 1 ∧ |τ n| ≤ Y) :
    ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 ≤
      2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        (1 + 2 * Real.log (N : ℝ))) * ∑ k ∈ Icc 1 N, ‖a k‖ ^ 2 := by
  classical
  have h0 := parity_sum_bound hMV N a Y hY (S.filter (fun n => n % 2 = 0)) τ
    (fun n hn => hτ n (mem_filter.1 hn).1) (by
      intro n hn m hm
      exact (mem_filter.1 hn).2.trans (mem_filter.1 hm).2.symm)
  have h1 := parity_sum_bound hMV N a Y hY (S.filter (fun n => ¬ n % 2 = 0)) τ
    (fun n hn => hτ n (mem_filter.1 hn).1) (by
      intro n hn m hm
      have hn0 := (mem_filter.1 hn).2
      have hm0 := (mem_filter.1 hm).2
      omega)
  have hsum := sum_filter_add_sum_filter_not (s := S) (p := fun n => n % 2 = 0)
    (f := fun n => ‖dpoly N a (τ n)‖ ^ 2)
  nlinarith

end SparseMV671

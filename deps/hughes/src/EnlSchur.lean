import RegDefs

/-!
# module 1 of the proof of `Clean.EnlErr` (n22): the weighted Schur test.

Adapted from the toolkit `Cln.isBound_schur` (n8), restated over `Reg.IsBound` only.
Rows weighted by `g > 0`, columns by `h > 0`: if `∑_i ‖M i j‖ g i / h j ≤ F` for every column `j` and
`∑_j ‖M i j‖ h j / g i ≤ Bk` for every row `i`, then `IsBound M (√(F Bk))`.
-/

namespace Clean.Enl

open Matrix Reg

theorem normSq_nonneg {m : Type} [Fintype m] (v : m → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem isBound_schur {m k : Type} [Fintype m] [Fintype k] (M : Matrix m k ℂ)
    (g : m → ℝ) (h : k → ℝ) (hg : ∀ i, 0 < g i) (hh : ∀ j, 0 < h j) (F Bk : ℝ)
    (hF : ∀ j, ∑ i, ‖M i j‖ * (g i / h j) ≤ F)
    (hBk : ∀ i, ∑ j, ‖M i j‖ * (h j / g i) ≤ Bk) :
    IsBound M (Real.sqrt (F * Bk)) := by
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i0⟩⟩
  · have h0 : normSq (M *ᵥ x) = 0 := by unfold normSq; exact Finset.sum_of_isEmpty _
    rw [h0]; exact mul_nonneg (sq_nonneg _) (normSq_nonneg x)
  rcases isEmpty_or_nonempty k with hk | ⟨⟨j0⟩⟩
  · have h0 : normSq x = 0 := by unfold normSq; exact Finset.sum_of_isEmpty _
    have h1 : M *ᵥ x = 0 := by
      funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_of_isEmpty]
    rw [h0, h1]; simp [normSq]
  have hBk0 : 0 ≤ Bk := le_trans (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (norm_nonneg _) (div_nonneg (hh j).le (hg i0).le))) (hBk i0)
  have hF0 : 0 ≤ F := le_trans (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (div_nonneg (hg i).le (hh j0).le))) (hF j0)
  have hrow : ∀ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ Bk * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := by
    intro i
    have h1 : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => norm_mul _ _)))
    have h2 : ‖(M *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 ≤
        (∑ j, ‖M i j‖ * (h j / g i)) * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro j _; exact mul_nonneg (norm_nonneg _) (div_nonneg (hh j).le (hg i).le)
      · intro j _
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg (hg i).le (hh j).le))
          (sq_nonneg _)
      · intro j _
        have hr : (h j / g i) * (g i / h j) = 1 := by
          rw [div_mul_div_comm, mul_comm (h j) (g i), div_self (mul_ne_zero (hg i).ne' (hh j).ne')]
        apply le_of_eq
        calc (‖M i j‖ * ‖x j‖) ^ 2
            = ‖M i j‖ * ‖M i j‖ * ‖x j‖ ^ 2 * ((h j / g i) * (g i / h j)) := by rw [hr]; ring
          _ = ‖M i j‖ * (h j / g i) * (‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2) := by ring
    have h4 : (∑ j, ‖M i j‖ * (h j / g i)) * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 ≤
        Bk * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right (hBk i)
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (norm_nonneg _)
        (div_nonneg (hg i).le (hh j).le)) (sq_nonneg _))
    exact h2.trans (h3.trans h4)
  have hswap : ∑ i, ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 =
      ∑ j, (∑ i, ‖M i j‖ * (g i / h j)) * ‖x j‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
  have hcol : ∑ j, (∑ i, ‖M i j‖ * (g i / h j)) * ‖x j‖ ^ 2 ≤ F * normSq x := by
    unfold normSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hF j) (sq_nonneg _))
  rw [Real.sq_sqrt (mul_nonneg hF0 hBk0)]
  calc normSq (M *ᵥ x) = ∑ i, ‖(M *ᵥ x) i‖ ^ 2 := rfl
    _ ≤ ∑ i, Bk * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := Finset.sum_le_sum (fun i _ => hrow i)
    _ = Bk * ∑ i, ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := by rw [Finset.mul_sum]
    _ = Bk * ∑ j, (∑ i, ‖M i j‖ * (g i / h j)) * ‖x j‖ ^ 2 := by rw [hswap]
    _ ≤ Bk * (F * normSq x) := mul_le_mul_of_nonneg_left hcol hBk0
    _ = F * Bk * normSq x := by ring

/-- One weight on a square matrix, equal row and column bound `α ≥ 0`: `IsBound M α`. -/
theorem isBound_schur_one {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (α : ℝ) (hα : 0 ≤ α)
    (hcol : ∀ t, ∑ s, ‖M s t‖ * (w s / w t) ≤ α)
    (hrow : ∀ s, ∑ t, ‖M s t‖ * (w t / w s) ≤ α) :
    IsBound M α := by
  have h := isBound_schur M w w hw hw α α hcol hrow
  rwa [Real.sqrt_mul_self hα] at h

end Clean.Enl

import DirtyT2

/-!
Proof of `Dirty.Schur` (node n8, frozen in DirtyT2.lean): the weighted Schur test (eq:schur),
the paper line 777, with the weight `gw` of line 776.

The argument. Write `w = gw` (positive, because every `L p` is nonempty, so `n p ≥ 1`). For a row `s`,
`|(Mx)_s| ≤ ∑_t |M(s,t)| |x_t|`, and by Cauchy–Schwarz with `r_t = |M(s,t)||x_t|`,
`f_t = |M(s,t)| w_t/w_s`, `g_t = |M(s,t)| (w_s/w_t) |x_t|²` (so `r_t² = f_t g_t`),
`|(Mx)_s|² ≤ (∑_t f_t)(∑_t g_t) ≤ cBk ∑_t g_t`. Summing over `s` and exchanging the sums,
`‖Mx‖² ≤ cBk ∑_t |x_t|² ∑_s |M(s,t)| w_s/w_t ≤ cBk cF ‖x‖²`. If the index type is empty both sides
are `0`; otherwise the hypotheses force `cF, cBk ≥ 0`, so `√(cF cBk)² = cF cBk`.
-/

namespace Dirty

open Reg Matrix

/-- The weight of line 776 is positive. -/
theorem gw_pos262 (D : Setup) (q : Quad D) : 0 < gw D q := by
  unfold gw
  apply Finset.prod_pos
  intro p _
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  have h : 0 < n D p := Fintype.card_pos
  exact_mod_cast h

/-- The weighted Schur test for an arbitrary finite index type and positive weight, squared form. -/
theorem weighted_schur262 {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (M : Matrix ι ι ℂ) (cF cBk : ℝ) (hcBk : 0 ≤ cBk)
    (hF : ∀ t, ∑ s, ‖M s t‖ * (w s / w t) ≤ cF)
    (hBk : ∀ s, ∑ t, ‖M s t‖ * (w t / w s) ≤ cBk) (x : ι → ℂ) :
    normSq (M *ᵥ x) ≤ cF * cBk * normSq x := by
  -- the row estimate
  have hrow : ∀ s, ‖(M *ᵥ x) s‖ ^ 2 ≤ cBk * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := by
    intro s
    have h1 : ‖(M *ᵥ x) s‖ ≤ ∑ t, ‖M s t‖ * ‖x t‖ := by
      have hmv : (M *ᵥ x) s = ∑ t, M s t * x t := rfl
      rw [hmv]
      refine (norm_sum_le _ _).trans ?_
      exact le_of_eq (Finset.sum_congr rfl (fun t _ => norm_mul _ _))
    have h2 : ‖(M *ᵥ x) s‖ ^ 2 ≤ (∑ t, ‖M s t‖ * ‖x t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ t, ‖M s t‖ * ‖x t‖) ^ 2 ≤
        (∑ t, ‖M s t‖ * (w t / w s)) * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro t _
        exact mul_nonneg (norm_nonneg _) (div_nonneg (hw t).le (hw s).le)
      · intro t _
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg (hw s).le (hw t).le))
          (sq_nonneg _)
      · intro t _
        have hs : w s ≠ 0 := (hw s).ne'
        have ht : w t ≠ 0 := (hw t).ne'
        have hr : (w t / w s) * (w s / w t) = 1 := by
          rw [div_mul_div_comm, mul_comm (w t) (w s), div_self (mul_ne_zero hs ht)]
        apply le_of_eq
        calc (‖M s t‖ * ‖x t‖) ^ 2
            = ‖M s t‖ * ‖M s t‖ * ‖x t‖ ^ 2 * ((w t / w s) * (w s / w t)) := by
              rw [hr]; ring
          _ = ‖M s t‖ * (w t / w s) * (‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2) := by ring
    have h4 : (∑ t, ‖M s t‖ * (w t / w s)) * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 ≤
        cBk * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right (hBk s)
      apply Finset.sum_nonneg
      intro t _
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg (hw s).le (hw t).le))
        (sq_nonneg _)
    exact h2.trans (h3.trans h4)
  -- sum over the rows and exchange the sums
  have hswap : ∑ s, ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 =
      ∑ t, (∑ s, ‖M s t‖ * (w s / w t)) * ‖x t‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_mul]
  have hcol : ∑ t, (∑ s, ‖M s t‖ * (w s / w t)) * ‖x t‖ ^ 2 ≤ cF * normSq x := by
    unfold normSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_mul_of_nonneg_right (hF t) (sq_nonneg _)
  calc normSq (M *ᵥ x) = ∑ s, ‖(M *ᵥ x) s‖ ^ 2 := rfl
    _ ≤ ∑ s, cBk * ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := Finset.sum_le_sum (fun s _ => hrow s)
    _ = cBk * ∑ s, ∑ t, ‖M s t‖ * (w s / w t) * ‖x t‖ ^ 2 := by rw [Finset.mul_sum]
    _ = cBk * ∑ t, (∑ s, ‖M s t‖ * (w s / w t)) * ‖x t‖ ^ 2 := by rw [hswap]
    _ ≤ cBk * (cF * normSq x) := mul_le_mul_of_nonneg_left hcol hcBk
    _ = cF * cBk * normSq x := by ring

/-- `Dirty.Schur` (n8). -/
theorem schur_proof262 : Schur := by
  intro D B M cF cBk hF hBk
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rcases isEmpty_or_nonempty (QuadB D B) with hE | ⟨⟨s0⟩⟩
  · -- empty index type: both sides are `0`
    have h0 : ∀ v : QuadB D B → ℂ, normSq v = 0 := by
      intro v
      unfold normSq
      exact Finset.sum_of_isEmpty _
    rw [h0, h0, mul_zero]
  · have hterm : ∀ s t : QuadB D B, 0 ≤ ‖M s t‖ * (gw D t.1 / gw D s.1) := fun s t =>
      mul_nonneg (norm_nonneg _) (div_nonneg (gw_pos262 D t.1).le (gw_pos262 D s.1).le)
    have hBk0 : 0 ≤ cBk :=
      le_trans (Finset.sum_nonneg (fun t _ => hterm s0 t)) (hBk s0)
    have hterm' : ∀ s t : QuadB D B, 0 ≤ ‖M s t‖ * (gw D s.1 / gw D t.1) := fun s t =>
      mul_nonneg (norm_nonneg _) (div_nonneg (gw_pos262 D s.1).le (gw_pos262 D t.1).le)
    have hF0 : 0 ≤ cF :=
      le_trans (Finset.sum_nonneg (fun s _ => hterm' s s0)) (hF s0)
    have hF' : ∀ t : QuadB D B, ∑ s : QuadB D B, ‖M s t‖ * (gw D s.1 / gw D t.1) ≤ cF := by
      intro t
      have h := hF t
      unfold colW at h
      exact h
    have hBk' : ∀ s : QuadB D B, ∑ t : QuadB D B, ‖M s t‖ * (gw D t.1 / gw D s.1) ≤ cBk := by
      intro s
      have h := hBk s
      unfold rowW at h
      exact h
    have hw : ∀ q : QuadB D B, 0 < gw D q.1 := fun q => gw_pos262 D q.1
    have hmain : normSq (M *ᵥ x) ≤ cF * cBk * normSq x :=
      weighted_schur262 (ι := QuadB D B) (fun q : QuadB D B => gw D q.1) hw M cF cBk hBk0
        hF' hBk' x
    rw [Real.sq_sqrt (mul_nonneg hF0 hBk0)]
    exact hmain

end Dirty

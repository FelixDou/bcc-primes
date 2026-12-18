import Cof2VrB

/-!
# SmL1109: `Cof2VrB.SmoothL1` from `Cof2VrB.InvTotient`

Cofactor2, Fresh namespace `SmL1109`.
`‖S_{t,E}(N,r)‖ ≤ ∑_{e ≤ E} 1/φ(e) ≤ e (1 + log E) = e (1 + L/100) ≤ 2 e L` for `x ≥ e`.
-/

namespace SmL1109

open Finset Cof2Plan

theorem abs_muE_le (x : ℝ) (fa : ℕ) (ν : ℤ) (t : ℝ) (e : ℕ) : |muE x fa ν t e| ≤ 1 := by
  unfold muE
  split_ifs
  · unfold mu
    have := ArithmeticFunction.abs_moebius_le_one (n := e)
    exact_mod_cast this
  · simp

theorem muE_eq_zero (x : ℝ) (fa : ℕ) (ν : ℤ) (t : ℝ) (e : ℕ) (h : ¬ ((e : ℝ) ≤ x ^ (1 / 100 : ℝ))) :
    muE x fa ν t e = 0 := by
  unfold muE
  split_ifs with h'
  · exact absurd h'.2 h
  · rfl

theorem smoothL1 (hI : Cof2VrB.InvTotient) : Cof2VrB.SmoothL1 := by
  refine ⟨2 * Real.exp 1, Real.exp 1, by positivity, ?_⟩
  intro x hx fa ν t r N
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  set E : ℝ := x ^ (1 / 100 : ℝ) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow hx1 (by norm_num)
  have hlogE : Real.log E = (1/100) * Real.log x := by
    rw [hE, Real.log_rpow hx0]
  set S := (Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊).filter (fun y : ℕ => r ∣ y ∧ Nat.Coprime y N) with hS
  have h1 : ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν t y : ℝ) : ℂ)) r N‖ ≤
      ∑ y ∈ S, |muE x fa ν t y| / (y.totient : ℝ) := by
    unfold TypeI.Vr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Nat.abs_cast]
  have h2 : ∑ y ∈ S, |muE x fa ν t y| / (y.totient : ℝ) =
      ∑ y ∈ S.filter (fun y : ℕ => (y : ℝ) ≤ E), |muE x fa ν t y| / (y.totient : ℝ) := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro y _ hy
    by_contra hc
    apply hy
    rw [muE_eq_zero x fa ν t y hc, abs_zero, zero_div]
  have h3 : ∑ y ∈ S.filter (fun y : ℕ => (y : ℝ) ≤ E), |muE x fa ν t y| / (y.totient : ℝ) ≤
      ∑ y ∈ S.filter (fun y : ℕ => (y : ℝ) ≤ E), (1 : ℝ) / (y.totient : ℝ) := by
    apply Finset.sum_le_sum
    intro y _
    exact div_le_div_of_nonneg_right (abs_muE_le x fa ν t y) (Nat.cast_nonneg _)
  have h4 : ∑ y ∈ S.filter (fun y : ℕ => (y : ℝ) ≤ E), (1 : ℝ) / (y.totient : ℝ) ≤
      ∑ y ∈ Icc 1 ⌊E⌋₊, (1 : ℝ) / (y.totient : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hy
      rw [Finset.mem_Icc]
      exact ⟨hy.1.1.1, Nat.le_floor hy.2⟩
    · intro y _ _
      positivity
  have h5 := hI E hE1
  rw [hlogE] at h5
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ ≤ _ := h4
    _ ≤ Real.exp 1 * (1 + (1/100) * Real.log x) := h5
    _ ≤ 2 * Real.exp 1 * Real.log x := by
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith

end SmL1109

import MsPlan

namespace MellinWork721
open Finset

/-- Precise reduction of the remaining Rankin statement to a finite smooth moment bound.
The moment estimate is an explicit hypothesis here, and is NOT claimed to be proved. -/
theorem rankin_of_smooth_moment (M : ℝ)
    (hmoment : ∀ (lam : ℝ), 1 ≤ lam → ∀ N : ℕ,
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam),
        (n : ℝ) ^ (-1 + 1 / (16 * lam)) ≤ M * lam) : ArcsMSPlan.Rankin := by
  classical
  have hM1 : 1 ≤ M := by
    have h := hmoment 1 le_rfl 1
    have hP : ∀ p ∈ (1 : ℕ).primeFactors, (p : ℝ) ≤ Real.exp 1 := by simp
    rw [Icc_self, filter_singleton, if_pos hP, sum_singleton] at h
    simpa using h
  have hM : 0 ≤ M := zero_le_one.trans hM1
  intro κ δ hκ hκ1 hδ
  refine ⟨M, δ / 32, Real.exp 1, by positivity, ?_⟩
  intro x hx D hD N
  let L := Real.log x
  let lam := L ^ (1 - κ)
  let α := 1 / (16 * lam)
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hL1 : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL : 0 < L := by linarith
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hL1 (by linarith)
  have hlam : 0 < lam := by linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hDpos : 0 < D := (Real.rpow_pos_of_pos hxpos δ).trans_le hD
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hlamL : lam ≤ L := by
    calc
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := Real.rpow_one L
  have hprod : lam * L ^ κ = L := by
    dsimp [lam]
    rw [← Real.rpow_add hL]
    have heq : (1 - κ) + κ = 1 := by ring
    rw [heq, Real.rpow_one]
  have hratio : L / lam = L ^ κ := (div_eq_iff hlam.ne').mpr (by nlinarith [hprod])
  have hlogD : δ * L ≤ Real.log D := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos δ) hD
    simpa only [Real.log_rpow hxpos] using h
  have hlogT : δ * L / 2 ≤ Real.log (Real.sqrt D) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hDpos]
    linarith
  have hTbound : (Real.sqrt D) ^ (-α) ≤ Real.exp (-(δ / 32 * L ^ κ)) := by
    rw [Real.rpow_def_of_pos hsqrt]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (δ * L / 2) * (-α) := mul_le_mul_of_nonpos_right hlogT (by linarith)
      _ = -(δ / 32 * (L / lam)) := by dsimp [α]; field_simp; ring
      _ = _ := by rw [hratio]
  let S : Finset ℕ := (Icc 1 N).filter (fun n : ℕ =>
    Real.sqrt D < (n : ℝ) ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam)
  let T : Finset ℕ := (Icc 1 N).filter (fun n : ℕ =>
    ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam)
  have hsub : S ⊆ T := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩
  have hterm : ∀ n ∈ S, 1 / (n : ℝ) ≤ (Real.sqrt D) ^ (-α) * (n : ℝ) ^ (-1 + α) := by
    intro n hn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
    have hTn : Real.sqrt D ≤ (n : ℝ) := (mem_filter.mp hn).2.1.le
    have hneg : (n : ℝ) ^ (-α) ≤ (Real.sqrt D) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hsqrt hTn (by linarith)
    calc
      _ = (n : ℝ) ^ (-α) * (n : ℝ) ^ (-1 + α) := by
        rw [← Real.rpow_add hnp]
        have heq : -α + (-1 + α) = (-1 : ℝ) := by ring
        rw [heq, Real.rpow_neg_one]
        exact one_div _
      _ ≤ _ := mul_le_mul_of_nonneg_right hneg (Real.rpow_nonneg hnp.le _)
  calc
    _ ≤ ∑ n ∈ S, (Real.sqrt D) ^ (-α) * (n : ℝ) ^ (-1 + α) := sum_le_sum hterm
    _ = (Real.sqrt D) ^ (-α) * (∑ n ∈ S, (n : ℝ) ^ (-1 + α)) := (mul_sum ..).symm
    _ ≤ (Real.sqrt D) ^ (-α) * (∑ n ∈ T, (n : ℝ) ^ (-1 + α)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (Real.rpow_nonneg hsqrt.le _)
    _ ≤ Real.exp (-(δ / 32 * L ^ κ)) * (M * lam) :=
      mul_le_mul hTbound (hmoment lam hlam1 N)
        (sum_nonneg (by intros; positivity)) (Real.exp_pos _).le
    _ ≤ Real.exp (-(δ / 32 * L ^ κ)) * (M * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlamL hM) (Real.exp_pos _).le
    _ = M * Real.log x * Real.exp (-(δ / 32 * Real.log x ^ κ)) := by dsimp [L]; ring

end MellinWork721

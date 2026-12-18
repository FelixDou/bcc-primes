import ReduceDraft951

noncomputable section
open Finset Real
namespace ReduceProbe951

def affineNat (fa : ℕ) (ν : ℤ) (n : ℕ) : ℕ := ((fa : ℤ) * (n : ℤ) + ν).toNat

/-- Reindex only the positive values; all collapsed toNat zeros have divisor count zero. -/
theorem affine_moment_transport (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (M H : ℕ)
    (hH : ∀ n ∈ Icc 1 M, affineNat fa ν n ≤ H) :
    (∑ n ∈ Icc 1 M, ((affineNat fa ν n).divisors.card : ℝ) ^ 2) ≤
      ∑ m ∈ Icc 1 H, (m.divisors.card : ℝ) ^ 2 := by
  classical
  let S := (Icc 1 M).filter (fun n => 0 < affineNat fa ν n)
  have heq : (∑ n ∈ Icc 1 M, ((affineNat fa ν n).divisors.card : ℝ) ^ 2) =
      ∑ n ∈ S, ((affineNat fa ν n).divisors.card : ℝ) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hns
    have hz : affineNat fa ν n = 0 := by
      have hnot : ¬ 0 < affineNat fa ν n := by
        intro hh
        exact hns (mem_filter.mpr ⟨hn, hh⟩)
      omega
    simp [hz]
  have hinj : Set.InjOn (affineNat fa ν) (S : Set ℕ) := by
    intro m hm n hn heq
    have hm0 : 0 < (fa : ℤ) * m + ν := Int.pos_iff_toNat_pos.mpr (mem_filter.mp hm).2
    have hn0 : 0 < (fa : ℤ) * n + ν := Int.pos_iff_toNat_pos.mpr (mem_filter.mp hn).2
    have hEq : (fa : ℤ) * m + ν = (fa : ℤ) * n + ν := by
      have hcast := congrArg (fun k : ℕ => (k : ℤ)) heq
      dsimp [affineNat] at hcast
      simpa only [Int.toNat_of_nonneg hm0.le, Int.toNat_of_nonneg hn0.le] using hcast
    have hfa0 : (0 : ℤ) < fa := by exact_mod_cast hfa
    have : (m : ℤ) = n := by nlinarith
    exact_mod_cast this
  have hsub : S.image (affineNat fa ν) ⊆ Icc 1 H := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨(mem_filter.mp hn).2, hH n (mem_filter.mp hn).1⟩
  rw [heq, ← Finset.sum_image (f := fun m : ℕ => (m.divisors.card : ℝ) ^ 2) hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)

/-- Only the unshifted second moment is assumed; its proof remains a separate task. -/
theorem affine_second_moment_of (hmoment : TauSecondMoment) : AffineTauSecondMoment := by
  intro fa hfa ν
  let c : ℝ := 4 * fa
  have hc : 4 ≤ c := by dsimp [c]; exact_mod_cast (by omega : 4 ≤ 4 * fa)
  have hc0 : 0 < c := by linarith
  have hlogc : 0 ≤ log c := log_nonneg (by linarith)
  refine ⟨c * (2 + log c) ^ 3, max (exp 1) (ν.natAbs : ℝ), by positivity, ?_, fun x hx => ?_⟩
  · have he : (2 : ℝ) ≤ exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    exact he.trans (le_max_left _ _)
  have hxexp : exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := (exp_pos 1).trans_le hxexp
  have hL : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) hxexp
  have hν : (ν.natAbs : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hH : ∀ n ∈ Icc 1 ⌊2 * x⌋₊, affineNat fa ν n ≤ ⌊c * x⌋₊ := by
    intro n hn
    by_cases hzero : affineNat fa ν n = 0
    · simp [hzero]
    have hpos : 0 < (fa : ℤ) * n + ν := Int.pos_iff_toNat_pos.mpr (Nat.pos_of_ne_zero hzero)
    have hnR : (n : ℝ) ≤ 2 * x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
    have hνR : (ν : ℝ) ≤ ν.natAbs := by
      have h : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := Int.cast_le.mpr Int.le_natAbs
      simpa only [Int.cast_natCast] using h
    have hval : (affineNat fa ν n : ℝ) = (fa : ℝ) * n + ν := by
      have := Int.toNat_of_nonneg hpos.le
      exact_mod_cast this
    apply Nat.le_floor
    rw [hval]
    have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
    have hmul := mul_le_mul_of_nonneg_left hnR (Nat.cast_nonneg fa)
    dsimp [c]
    nlinarith
  have hH1 : 1 ≤ ⌊c * x⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ c * x)).mpr
    have hx1 : 1 ≤ x := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
    have h := mul_le_mul hc hx1 (by norm_num : (0 : ℝ) ≤ 1) hc0.le
    norm_num at h ⊢
    linarith
  have hcard : (⌊c * x⌋₊ : ℝ) ≤ c * x := Nat.floor_le (by positivity)
  have hlogH : log (⌊c * x⌋₊ : ℝ) ≤ log c + log x := by
    rw [← log_mul hc0.ne' hx0.ne']
    exact log_le_log (by exact_mod_cast hH1) hcard
  have hlinear : 1 + log (⌊c * x⌋₊ : ℝ) ≤ (2 + log c) * log x := by
    nlinarith
  have hnonneg : 0 ≤ 1 + log (⌊c * x⌋₊ : ℝ) := by
    have := log_nonneg (by exact_mod_cast hH1 : (1 : ℝ) ≤ ⌊c * x⌋₊)
    linarith
  have hpow : (1 + log (⌊c * x⌋₊ : ℝ)) ^ 3 ≤ ((2 + log c) * log x) ^ 3 :=
    pow_le_pow_left₀ hnonneg hlinear 3
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊c * x⌋₊, (m.divisors.card : ℝ) ^ 2 :=
      affine_moment_transport fa ν hfa ⌊2 * x⌋₊ ⌊c * x⌋₊ hH
    _ ≤ (⌊c * x⌋₊ : ℝ) * (1 + log (⌊c * x⌋₊ : ℝ)) ^ 3 := hmoment _ hH1
    _ ≤ (c * x) * ((2 + log c) * log x) ^ 3 :=
      mul_le_mul hcard hpow (by positivity) (by positivity)
    _ = c * (2 + log c) ^ 3 * x * log x ^ (3 : ℕ) := by ring

end ReduceProbe951

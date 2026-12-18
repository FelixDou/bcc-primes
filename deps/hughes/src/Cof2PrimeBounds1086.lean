import Cof2Plan
import MertensV3TransferDefs

namespace Cof2PrimeBounds1086
open Finset Real

/-- The prime 2 and the band above 2 partition the primes up to y. -/
theorem harmonic_band (y : ℝ) (hy : 2 ≤ y) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) =
      1 / 2 + Band.Vsum (log y / log 2) (log 2) := by
  have hl : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have he : exp (log y / log 2 * log 2) = y := by
    rw [div_mul_cancel₀ _ hl, exp_log (by linarith)]
  unfold Band.Vsum
  rw [he, exp_log (by norm_num : (0 : ℝ) < 2)]
  have hs : Nat.primesLE ⌊y⌋₊ = insert 2
      ((range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < (p : ℝ))) := by
    ext p
    simp only [Nat.mem_primesLE, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hp, hprime⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨hp, hprime, by
          exact_mod_cast (lt_of_le_of_ne hprime.two_le (Ne.symm h2))⟩
    · rintro (rfl | ⟨hp, hprime, _⟩)
      · exact ⟨(Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ y)).mpr hy, Nat.prime_two⟩
      · exact ⟨hp, hprime⟩
  rw [hs, sum_insert (by simp)]
  norm_num

/-- The band estimate gives a constant uniform over every real y >= 2. -/
theorem harmonic_upper (hf : MertensV3.First) (ha : MertensV3.PartialSummation) :
    ∃ D : ℝ, ∀ y : ℝ, 2 ≤ y →
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) ≤ log (log y) + D := by
  obtain ⟨C, _, hC⟩ := ha.2.2 hf
  refine ⟨1 / 2 - log (log 2) + C / log 2, fun y hy => ?_⟩
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hl : log 2 ≤ log y := log_le_log (by norm_num) hy
  have hc : 1 ≤ log y / log 2 := (le_div_iff₀ hl2).2 (by simpa using hl)
  have hh := (abs_le.mp (hC (log y / log 2) hc (log 2) le_rfl)).2
  rw [harmonic_band y hy, log_div (by linarith : log y ≠ 0) hl2.ne'] at *
  linarith

/-- Exact telescoping includes the empty case M = 0. -/
theorem telescope (M : ℕ) :
    (∑ n ∈ Icc 1 M, ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹)) =
      1 - ((M : ℝ) + 1)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Summing the positive quadratic correction over primes costs at most 1. -/
theorem correction_sum (y : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
  have ht (p : ℕ) (hp : 2 ≤ p) :
      1 / ((p : ℝ) * ((p : ℝ) - 1)) =
        ((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹ := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  have he : (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊,
        (((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹) := by
    apply sum_congr rfl
    intro p hp
    exact ht p (Nat.mem_primesLE.mp hp).2.two_le
  rw [he]
  have hs : (Nat.primesLE ⌊y⌋₊).image (fun p => p - 1) ⊆ Icc 1 ⌊y⌋₊ := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    obtain ⟨hp, hprime⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨by have := hprime.two_le; omega, by omega⟩
  have hi : Set.InjOn (fun p : ℕ => p - 1) (Nat.primesLE ⌊y⌋₊ : Set ℕ) := by
    intro p hp q hq heq
    change p - 1 = q - 1 at heq
    have := (Nat.mem_primesLE.mp hp).2.two_le
    have := (Nat.mem_primesLE.mp hq).2.two_le
    omega
  rw [← Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) hi]
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro n hn _
      have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) hn').mpr (by linarith))
    _ ≤ 1 := by
      rw [telescope]
      have : 0 ≤ ((⌊y⌋₊ : ℝ) + 1)⁻¹ := by positivity
      linarith

/-- A pointwise exponential majorant of an Euler factor. -/
theorem factor_upper (p : ℝ) (hp : 2 ≤ p) :
    (1 - p⁻¹)⁻¹ ≤ exp (p⁻¹ + 1 / (p * (p - 1))) := by
  have hpi : p⁻¹ ≤ 1 / 2 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
  have hpos : 0 < (1 - p⁻¹)⁻¹ := inv_pos.mpr (by linarith)
  apply (log_le_iff_le_exp hpos).mp
  have hh := log_le_sub_one_of_pos hpos
  have he : (1 - p⁻¹)⁻¹ - 1 = p⁻¹ + 1 / (p * (p - 1)) := by
    field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
    <;> ring
  linarith

/-- Uses exactly the two frozen Mertens statements, in the displayed order. -/
theorem primeBounds (hf : MertensV3.First) (ha : MertensV3.PartialSummation) :
    Cof2Plan.PrimeBounds := by
  obtain ⟨D, hD⟩ := harmonic_upper hf ha
  constructor
  · refine ⟨D, fun y hy => ?_⟩
    simpa only [Nat.primesLE_eq_filter_Icc_one] using hD y (by linarith)
  · refine ⟨exp (D + 1), fun y hy => ?_⟩
    have hl : 0 < log y := log_pos (by linarith)
    have hb : (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹)⁻¹) ≤
        exp ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) +
          ∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [← Finset.sum_add_distrib, Real.exp_sum]
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp'
        exact inv_nonneg.mpr (by linarith)
      · intro p hp
        exact factor_upper p (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le)
    have hc := correction_sum y
    have hd := hD y (by linarith)
    have he : exp (log (log y) + D + 1) = exp (D + 1) * log y := by
      rw [show log (log y) + D + 1 = (D + 1) + log (log y) by ring,
        exp_add, exp_log hl]
    have hu : (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹)⁻¹) ≤ exp (D + 1) * log y :=
      hb.trans ((Real.exp_le_exp.mpr (by simpa only [one_div] using (show
        (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) +
          (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
            log (log y) + D + 1 by linarith))).trans_eq he)
    simpa only [Nat.primesLE_eq_filter_Icc_one, one_div] using hu

end Cof2PrimeBounds1086
import RankinProduct951

noncomputable section
open Finset Real
namespace ReduceProbe951

def primeHarmonic (Z : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊Z⌋₊, (p : ℝ)⁻¹

theorem primeHarmonic_eq_band (Z : ℝ) (hZ : 2 ≤ Z) :
    primeHarmonic Z = 1 / 2 + Band.Vsum (log Z / log 2) (log 2) := by
  have hlog2 : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hexp : exp (log Z / log 2 * log 2) = Z := by
    rw [div_mul_cancel₀ _ hlog2, exp_log (by linarith)]
  unfold primeHarmonic Band.Vsum
  rw [hexp, exp_log (by norm_num : (0 : ℝ) < 2)]
  have hset : Nat.primesLE ⌊Z⌋₊ = insert 2
      ((range (⌊Z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < (p : ℝ))) := by
    ext p
    simp only [Nat.mem_primesLE, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hple, hprime⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr ⟨hple, hprime, by exact_mod_cast (lt_of_le_of_ne hprime.two_le (Ne.symm hp2))⟩
    · rintro (rfl | ⟨hple, hprime, _⟩)
      · exact ⟨(Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ Z)).mpr hZ, Nat.prime_two⟩
      · exact ⟨hple, hprime⟩
  rw [hset, sum_insert (by simp)]
  congr 1
  · norm_num
  · apply sum_congr rfl
    intro p _
    simp [one_div]

theorem primeHarmonic_upper (hfirst : MertensV3.First)
    (hpartial : MertensV3.PartialSummation) :
    ∃ D : ℝ, ∀ Z : ℝ, 2 ≤ Z → primeHarmonic Z ≤ log (log Z) + D := by
  obtain ⟨C, _, hC⟩ := hpartial.2.2 hfirst
  refine ⟨1 / 2 - log (log 2) + C / log 2, fun Z hZ => ?_⟩
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlog : log 2 ≤ log Z := log_le_log (by norm_num) hZ
  have hc : 1 ≤ log Z / log 2 := (le_div_iff₀ hlog2).2 (by simpa using hlog)
  have hh := (abs_le.mp (hC (log Z / log 2) hc (log 2) le_rfl)).2
  rw [primeHarmonic_eq_band Z hZ, log_div (by linarith : log Z ≠ 0) hlog2.ne'] at *
  linarith

theorem reciprocal_tail_telescope (M : ℕ) :
    (∑ n ∈ Icc 1 M, ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹)) =
      1 - ((M : ℝ) + 1)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem prime_double_reciprocal_sum (Z : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊Z⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
  have hterm (p : ℕ) (hp : 2 ≤ p) :
      1 / ((p : ℝ) * ((p : ℝ) - 1)) =
        ((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹ := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  have heq : (∑ p ∈ Nat.primesLE ⌊Z⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑ p ∈ Nat.primesLE ⌊Z⌋₊,
        (((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹) := by
    apply sum_congr rfl
    intro p hp
    exact hterm p (Nat.mem_primesLE.mp hp).2.two_le
  rw [heq]
  have hsub : (Nat.primesLE ⌊Z⌋₊).image (fun p => p - 1) ⊆ Icc 1 ⌊Z⌋₊ := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨by have := hprime.two_le; omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (Nat.primesLE ⌊Z⌋₊ : Set ℕ) := by
    intro p hp q hq heq
    change p - 1 = q - 1 at heq
    have := (Nat.mem_primesLE.mp hp).2.two_le
    have := (Nat.mem_primesLE.mp hq).2.two_le
    omega
  rw [← Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) hinj]
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊Z⌋₊, ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) hn').mpr (by linarith))
    _ ≤ 1 := by
      rw [reciprocal_tail_telescope]
      have : 0 ≤ ((⌊Z⌋₊ : ℝ) + 1)⁻¹ := by positivity
      linarith

theorem ordinary_factor_le (p : ℝ) (hp : 2 ≤ p) :
    (1 - p⁻¹)⁻¹ ≤ exp (p⁻¹ + 1 / (p * (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hpinv : p⁻¹ ≤ 1 / 2 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
  have hpos : 0 < (1 - p⁻¹)⁻¹ := inv_pos.mpr (by linarith)
  apply (log_le_iff_le_exp hpos).mp
  have h := log_le_sub_one_of_pos hpos
  have heq : (1 - p⁻¹)⁻¹ - 1 = p⁻¹ + 1 / (p * (p - 1)) := by
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  linarith

theorem ordinary_upper_of_harmonic
    (hH : ∃ D : ℝ, ∀ Z : ℝ, 2 ≤ Z → primeHarmonic Z ≤ log (log Z) + D) :
    OrdinaryProductUpper := by
  obtain ⟨D, hD⟩ := hH
  refine ⟨exp (D + 1), exp_pos _, fun Z hZ => ?_⟩
  have hlog : 0 < log Z := log_pos (by linarith)
  have hbound : ordinaryProduct Z ≤
      exp (primeHarmonic Z + ∑ p ∈ Nat.primesLE ⌊Z⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    unfold ordinaryProduct primeHarmonic
    rw [← Finset.sum_add_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp'
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      exact ordinary_factor_le p (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le)
  calc
    ordinaryProduct Z ≤ exp (primeHarmonic Z +
      ∑ p ∈ Nat.primesLE ⌊Z⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := hbound
    _ ≤ exp (log (log Z) + D + 1) := Real.exp_le_exp.mpr (by
      have := hD Z hZ
      have := prime_double_reciprocal_sum Z
      linarith)
    _ = exp (D + 1) * log Z := by
      rw [show log (log Z) + D + 1 = (D + 1) + log (log Z) by ring, exp_add, exp_log hlog]

theorem ordinary_upper_of_pack (hfirst : MertensV3.First)
    (hpartial : MertensV3.PartialSummation) : OrdinaryProductUpper :=
  ordinary_upper_of_harmonic (primeHarmonic_upper hfirst hpartial)

theorem shifted_upper_of_pack (hfirst : MertensV3.First)
    (hpartial : MertensV3.PartialSummation) : ShiftedProductUpper :=
  shifted_upper_of hfirst (ordinary_upper_of_pack hfirst hpartial)

end ReduceProbe951

import F993MeanEuler
noncomputable section
open Classical Finset Real
namespace F993Mean

theorem primes_eq (M : ℕ) :
    (Icc 1 ⌊(M : ℝ)⌋₊).filter Nat.Prime = Nat.primesLE M := by
  ext p
  simp only [Nat.floor_natCast, mem_filter, mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp1,hpM⟩,hpp⟩
    exact ⟨hpM,hpp⟩
  · rintro ⟨hpM,hpp⟩
    exact ⟨⟨hpp.one_lt.le,hpM⟩,hpp⟩

theorem log_nat_nonneg (M : ℕ) : 0 ≤ log (M : ℝ) := by
  by_cases hM : M = 0
  · simp [hM]
  · apply log_nonneg
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hM)

theorem mean_bound (hPB : CofPlan.PrimeBounds) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ M : ℕ,
      (∑ n ∈ Icc 1 M, rho n) ≤ D*(1+log (M : ℝ)) := by
  obtain ⟨C,hC⟩ := hPB.2.1
  let C' := max C 1
  let D := 3*C'
  have hC' : 1 ≤ C' := le_max_right C 1
  have hD : 3 ≤ D := by dsimp [D]; linarith
  refine ⟨D, by linarith, ?_⟩
  intro M
  have hlog := log_nat_nonneg M
  by_cases hM : 3 ≤ M
  · have hP : 0 ≤ ∏ p ∈ Nat.primesLE M, (1-(p : ℝ)⁻¹)⁻¹ := by
      apply prod_nonneg
      intro p hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
      have hp0 : (0 : ℝ) < p := by linarith
      exact inv_nonneg.mpr (sub_nonneg.mpr ((inv_lt_one₀ hp0).mpr hp1).le)
    have hPM : (∏ p ∈ Nat.primesLE M, (1-(p : ℝ)⁻¹)⁻¹) ≤ C'*log (M : ℝ) := by
      have hb := hC (M : ℝ) (by exact_mod_cast hM)
      rw [primes_eq] at hb
      have hb' : (∏ p ∈ Nat.primesLE M, (1-(p : ℝ)⁻¹)⁻¹) ≤ C*log (M : ℝ) := by
        simpa only [one_div] using hb
      exact hb'.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hlog)
    calc
      _ ≤ ∏ p ∈ Nat.primesLE M, primeFactor p := finite_sum_le_euler M
      _ = (∏ p ∈ Nat.primesLE M, (1+1/((p : ℝ)*((p : ℝ)-1)))) *
          ∏ p ∈ Nat.primesLE M, (1-(p : ℝ)⁻¹)⁻¹ := by
        simp only [primeFactor, prod_mul_distrib]
      _ ≤ 3*(∏ p ∈ Nat.primesLE M, (1-(p : ℝ)⁻¹)⁻¹) :=
        mul_le_mul_of_nonneg_right (F993ProductTools.prime_prod_le_three M) hP
      _ ≤ 3*(C'*log (M : ℝ)) := mul_le_mul_of_nonneg_left hPM (by norm_num)
      _ ≤ D*(1+log (M : ℝ)) := by dsimp [D]; nlinarith
  · have hM2 : M ≤ 2 := by omega
    calc
      _ ≤ ∑ n ∈ Icc 1 2, rho n := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hM2⟩
        · intro n hn hn'
          unfold rho
          positivity
      _ = 2 := by
        rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 1+1)]
        norm_num [rho, Nat.totient_prime Nat.prime_two]
      _ ≤ D*(1+log (M : ℝ)) := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ D) hlog]

end F993Mean

import EngineB

namespace BNonVacProof

/-- Bertrand iteration with exact cardinality and an explicit common upper bound. -/
theorem prime_block (m N : ℕ) (hN : 0 < N) :
    ∃ s : Finset ℕ, s.card = m ∧
      ∀ p ∈ s, p.Prime ∧ N < p ∧ p ≤ 2 ^ m * N := by
  classical
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, hp⟩ := ih
    have hb : 0 < 2 ^ m * N := Nat.mul_pos (pow_pos (by decide) _) hN
    obtain ⟨q, hq, hqlo, hqhi⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ m * N) (Nat.ne_of_gt hb)
    have hn : N ≤ 2 ^ m * N := by
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      nlinarith
    have hqs : q ∉ s := by
      intro h
      exact (not_lt_of_ge (hp q h).2.2) hqlo
    refine ⟨insert q s, by simp [hqs, hs], ?_⟩
    intro p hp'
    rcases Finset.mem_insert.1 hp' with rfl | hp'
    · refine ⟨hq, lt_of_le_of_lt hn hqlo, ?_⟩
      calc p ≤ 2 * (2 ^ m * N) := hqhi
           _ = 2 ^ (m + 1) * N := by ring
    · obtain ⟨hprime, hlo, hhi⟩ := hp p hp'
      refine ⟨hprime, hlo, hhi.trans ?_⟩
      calc 2 ^ m * N ≤ 2 * (2 ^ m * N) := by omega
           _ = 2 ^ (m + 1) * N := by ring

/-- A logarithmic lower bound for w supplies any prescribed finite number of primes. -/
theorem primes_in_band (m : ℕ) (c w : ℝ) (hc : 2 ≤ c)
    (hw : (m : ℝ) * Real.log 2 ≤ w) :
    ∃ s : Finset ℕ, s.card = m ∧
      ∀ p ∈ s, p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c*w) := by
  have hw0 : 0 ≤ w := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) hw
  have hexp1 : 1 ≤ Real.exp w := Real.one_le_exp_iff.mpr hw0
  have hn : 0 < ⌊Real.exp w⌋₊ := by
    have := (Nat.one_le_floor_iff (Real.exp w)).mpr hexp1
    omega
  obtain ⟨s, hs, hp⟩ := prime_block m ⌊Real.exp w⌋₊ hn
  refine ⟨s, hs, ?_⟩
  intro p hp'
  obtain ⟨hprime, hlo, hhi⟩ := hp p hp'
  have hpow : (2 : ℝ) ^ m ≤ Real.exp w := by
    calc (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
           rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
         _ ≤ Real.exp w := Real.exp_le_exp.mpr hw
  have hN : (⌊Real.exp w⌋₊ : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos _).le
  have hupper : (p : ℝ) ≤ Real.exp (c*w) := by
    calc (p : ℝ) ≤ (2 : ℝ)^m * (⌊Real.exp w⌋₊ : ℝ) := by exact_mod_cast hhi
         _ ≤ Real.exp w * Real.exp w := mul_le_mul hpow hN (Nat.cast_nonneg _) (Real.exp_pos _).le
         _ = Real.exp (2*w) := by rw [two_mul, Real.exp_add]
         _ ≤ Real.exp (c*w) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hw0)
  refine ⟨hprime, ?_, hupper⟩
  have hl : (⌊Real.exp w⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlo)
  exact (Nat.lt_floor_add_one (Real.exp w)).trans_le hl

end BNonVacProof

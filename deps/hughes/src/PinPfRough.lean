import Cof2Pins

/-! Kernel proof of the frozen pin `Cof2Pins.LwRough` (node n51), all seven conjuncts:
for `n ≥ 1`, `Lw w n = cZ w` exactly when every prime factor of `n` exceeds `w` (both directions) and
`Lw w n = 0` when some prime `p ≤ w` divides `n`; `cZ w ≥ 1`; `Lw w 0 = cZ w` (`Nat.primeFactors 0 = ∅`);
for `w ≥ 2` the prime `2 ≤ w` divides `0`; for `w < 2`, `cZ w = 1` and `Lw w n = 1`. -/

namespace PinPfRough

open Finset

theorem one_le_cZ (w : ℝ) : 1 ≤ Rough.cZ w := by
  unfold Rough.cZ
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem RZ_eq_one_iff (w : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ArcsMS.RZ w n = 1 ↔ ∀ p : ℕ, p.Prime → p ∣ n → w < (p : ℝ) := by
  unfold ArcsMS.RZ
  have hn0 : n ≠ 0 := by omega
  constructor
  · intro h p hp hpn
    by_contra hc
    rw [ite_eq_right] at h
    · norm_num at h
    · intro hall
      exact hc (hall p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn0⟩))
  · intro h
    rw [ite_eq_left]
    intro p hp
    obtain ⟨hp1, hp2, _⟩ := Nat.mem_primeFactors.1 hp
    exact h p hp1 hp2

theorem RZ_cases (w : ℝ) (n : ℕ) : ArcsMS.RZ w n = 0 ∨ ArcsMS.RZ w n = 1 := by
  unfold ArcsMS.RZ
  split_ifs <;> simp

theorem rough : Cof2Pins.LwRough := by
  refine ⟨?_, ?_, ?_, one_le_cZ, ?_, ?_, ?_⟩
  · -- (i) no prime factor `≤ w` gives `Lw w n = cZ w`
    intro w n hn h
    unfold Cof2.Lw
    rw [(RZ_eq_one_iff w n hn).2 h, mul_one]
  · -- (ii) the converse, for `n ≥ 1`
    intro w n hn h
    unfold Cof2.Lw at h
    have hc : Rough.cZ w ≠ 0 := by linarith [one_le_cZ w]
    have : ArcsMS.RZ w n = 1 := mul_left_cancel₀ hc (by rw [mul_one]; exact h)
    exact (RZ_eq_one_iff w n hn).1 this
  · -- (iii) a prime factor `p ≤ w` gives `Lw w n = 0`
    rintro w n hn ⟨p, hp, hpn, hpw⟩
    unfold Cof2.Lw
    rcases RZ_cases w n with h | h
    · rw [h, mul_zero]
    · exact absurd ((RZ_eq_one_iff w n hn).1 h p hp hpn) (not_lt.2 hpw)
  · -- (v) `Lw w 0 = cZ w`
    intro w
    unfold Cof2.Lw ArcsMS.RZ
    simp
  · -- (vi) for `w ≥ 2`, the prime `2 ≤ w` divides `0`
    intro w hw h
    have := h 2 Nat.prime_two (dvd_zero 2)
    norm_num at this
    linarith
  · -- (vii) for `w < 2`: `cZ w = 1` and `Lw w n = 1`
    intro w n hw
    have hc : Rough.cZ w = 1 := by
      unfold Rough.cZ
      apply Finset.prod_eq_one
      intro p hp
      exfalso
      obtain ⟨hp1, hpp⟩ := Finset.mem_filter.1 hp
      have hle : p ≤ ⌊w⌋₊ := (Finset.mem_Icc.1 hp1).2
      have h2 := hpp.two_le
      have hw0 : 0 ≤ w := by
        by_contra hneg
        push Not at hneg
        have : ⌊w⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
        omega
      have : (p : ℝ) ≤ w := le_trans (by exact_mod_cast hle) (Nat.floor_le hw0)
      have : (2 : ℝ) ≤ p := by exact_mod_cast h2
      linarith
    refine ⟨hc, ?_⟩
    unfold Cof2.Lw
    rw [hc, one_mul]
    unfold ArcsMS.RZ
    rw [ite_eq_left]
    intro p hp
    have := (Nat.mem_primeFactors.1 hp).1.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith

end PinPfRough

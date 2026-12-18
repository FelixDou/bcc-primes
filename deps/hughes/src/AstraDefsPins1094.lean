import Cof2Pins

/-! Fresh proof of n57 after its two errata and statement audit were settled.
The immutable comments in Cof2Pins must be read with graph nodes n101 and n116.
Only the frozen mathematical proposition is proved here. -/
namespace AstraDefsPins1094

open Finset

/-- A decidable finite predicate used only to evaluate the model on [12,23]. -/
def primeDivisorsAbove (t n : ℕ) : Prop :=
  ∀ p ∈ Icc 2 n, p.Prime → p ∣ n → t < p

instance (t n : ℕ) : Decidable (primeDivisorsAbove t n) := by
  unfold primeDivisorsAbove
  infer_instance

theorem rough_evaluation (t n : ℕ) (hn : n ≠ 0) :
    ArcsMS.RZ (t : ℝ) n = if primeDivisorsAbove t n then 1 else 0 := by
  have equivalent : (∀ p ∈ n.primeFactors, (t : ℝ) < (p : ℝ)) ↔
      primeDivisorsAbove t n := by
    constructor
    · intro h p _ hp hdiv
      exact_mod_cast h p (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hn⟩)
    · intro h p hp
      obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      have hupper : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
      exact_mod_cast h p (mem_Icc.mpr ⟨hprime.two_le, hupper⟩) hprime hdiv
  unfold ArcsMS.RZ
  by_cases h : primeDivisorsAbove t n
  · rw [if_pos (equivalent.mpr h), if_pos h]
  · rw [if_neg (fun hbad => h (equivalent.mp hbad)), if_neg h]

theorem cz_two_half : Rough.cZ (5 / 2) = 2 := by
  have hf : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  unfold Rough.cZ
  rw [hf, show (Icc 1 2).filter Nat.Prime = {2} by decide]
  norm_num

theorem cz_four_nine : Rough.cZ (49 / 10) = 3 := by
  have hf : ⌊(49 / 10 : ℝ)⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  unfold Rough.cZ
  rw [hf, show (Icc 1 4).filter Nat.Prime = {2, 3} by decide]
  norm_num

theorem cz_three : Rough.cZ 3 = 3 := by
  unfold Rough.cZ
  rw [show ⌊(3 : ℝ)⌋₊ = 3 by simp,
    show (Icc 1 3).filter Nat.Prime = {2, 3} by decide]
  norm_num

theorem cz_five : Rough.cZ 5 = 15 / 4 := by
  unfold Rough.cZ
  rw [show ⌊(5 : ℝ)⌋₊ = 5 by simp,
    show (Icc 1 5).filter Nat.Prime = {2, 3, 5} by decide]
  norm_num

theorem cz_seven : Rough.cZ 7 = 35 / 8 := by
  unfold Rough.cZ
  rw [show ⌊(7 : ℝ)⌋₊ = 7 by simp,
    show (Icc 1 7).filter Nat.Prime = {2, 3, 5, 7} by decide]
  norm_num

theorem interval_at_half : Ioc ⌊(23 / 2 : ℝ)⌋₊ ⌊2 * (23 / 2 : ℝ)⌋₊ = Icc 12 23 := by
  have hf : ⌊(23 / 2 : ℝ)⌋₊ = 11 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [hf, show (2 : ℝ) * (23 / 2) = 23 by norm_num,
    show ⌊(23 : ℝ)⌋₊ = 23 by simp]
  decide

theorem model_sum : ∑ n ∈ Icc 12 23, Cof2.Lw 3 n = 12 := by
  have termwise : ∀ n ∈ Icc 12 23,
      Cof2.Lw 3 n = if primeDivisorsAbove 3 n then 3 else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (mem_Icc.mp hn).1
      omega
    have hr := rough_evaluation 3 n hn0
    norm_num at hr
    unfold Cof2.Lw
    rw [cz_three, hr]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl termwise, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const,
    show ((Icc 12 23).filter (primeDivisorsAbove 3)).card = 4 by decide]
  norm_num

theorem two_primes_exclude_power (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ IsPrimePow n := by
  intro h
  obtain ⟨r, _, unique⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  exact hpq ((unique p ⟨hp, hpn⟩).trans (unique q ⟨hq, hqn⟩).symm)

theorem mangoldt_sum : ∑ n ∈ Icc 12 23, ArithmeticFunction.vonMangoldt n =
    Real.log 2 + Real.log 13 + Real.log 17 + Real.log 19 + Real.log 23 := by
  have zero_term : ∀ n : ℕ, ¬ IsPrimePow n → ArithmeticFunction.vonMangoldt n = 0 := by
    intro n hn
    rw [ArithmeticFunction.vonMangoldt_apply, if_neg hn]
  have prime_term : ∀ p : ℕ, p.Prime →
      ArithmeticFunction.vonMangoldt p = Real.log p := by
    intro p hp
    exact ArithmeticFunction.vonMangoldt_apply_prime hp
  have power_term : ArithmeticFunction.vonMangoldt 16 = Real.log 2 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    simp
  have h15 : ¬ IsPrimePow 15 := two_primes_exclude_power 15 3 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : ¬ IsPrimePow 21 := two_primes_exclude_power 21 3 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show Icc 12 23 = Ico 12 24 by decide, Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [zero_term 12 (by decide), prime_term 13 (by norm_num), zero_term 14 (by decide),
    zero_term 15 h15, power_term, prime_term 17 (by norm_num), zero_term 18 (by decide),
    prime_term 19 (by norm_num), zero_term 20 (by decide), zero_term 21 h21,
    zero_term 22 (by decide), prime_term 23 (by norm_num)]
  push_cast
  ring

theorem defsPins : Cof2Pins.DefsPins := by
  have pf3 : Nat.primeFactors 3 = {3} := Nat.Prime.primeFactors (by norm_num)
  have pf5 : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors (by norm_num)
  have pf121 : Nat.primeFactors 121 = {11} := by
    rw [show (121 : ℕ) = 11 ^ 2 by norm_num,
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
  refine ⟨cz_two_half, cz_four_nine, cz_seven, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Cof2.Lw ArcsMS.RZ
    rw [cz_two_half, pf3]
    norm_num
  · unfold Cof2.Lw ArcsMS.RZ
    rw [cz_four_nine, pf5]
    norm_num
  · unfold Cof2.Lw ArcsMS.RZ
    rw [cz_five, pf5]
    norm_num
  · unfold Cof2.Lw ArcsMS.RZ
    rw [cz_seven, pf121]
    norm_num
  · intro x hx
    subst x
    exact interval_at_half
  · intro x w hx hw
    subst x
    subst w
    rw [interval_at_half, Finset.sum_sub_distrib, mangoldt_sum, model_sum]

/-- The non-integer floor pin excludes both erroneous replacement values. -/
theorem controls : Rough.cZ (5 / 2) ≠ 3 ∧ Rough.cZ (49 / 10) ≠ 15 / 4 := by
  rw [cz_two_half, cz_four_nine]
  norm_num


end AstraDefsPins1094

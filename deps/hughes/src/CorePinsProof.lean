import MertensCoreDefs

/-! Proof of the frozen `MertensV3.CorePins` (node n3). No hypotheses. -/

namespace MertensV3

open Finset

/-- 6 is not a prime power: 6 divides 2 * 3 with 2, 3 coprime, but divides neither. -/
lemma not_isPrimePow_six : ¬ IsPrimePow (6 : ℕ) := by
  intro h
  have h23 : Nat.Coprime 2 3 := by norm_num
  have := (h23.isPrimePow_dvd_mul h).1 (by norm_num)
  omega

lemma vonMangoldt_three : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
  norm_num

lemma vonMangoldt_two : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

lemma vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), vonMangoldt_two]

theorem corePins : CorePins := by
  refine ⟨fun _ => rfl, fun _ => rfl, Real.log_zero, Real.log_one, div_zero 1,
    Nat.floor_zero, Nat.floor_one, fun _ hx => Nat.floor_of_nonpos hx, ?_,
    ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
    vonMangoldt_two, vonMangoldt_four,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.2 not_isPrimePow_six, ?_, ?_, ?_, ?_, ?_,
    div_zero _⟩
  · -- every real x < 2: both sums are empty or carry only the zero term at m = 1
    intro x hx
    have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).2 (by exact_mod_cast hx)
    obtain h0 | h1 : ⌊x⌋₊ = 0 ∨ ⌊x⌋₊ = 1 := by omega
    · simp [primeLogSum, primePowerLogSum, h0, Nat.primesLE_zero]
    · simp [primeLogSum, primePowerLogSum, h1, Nat.primesLE_one]
  · -- A(2) = log 2 / 2
    simp only [primeLogSum, Nat.floor_ofNat, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · -- B(2) = log 2 / 2
    rw [primePowerLogSum, Nat.floor_ofNat, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_two]
    norm_num
  · -- A(4) = log 2 / 2 + log 3 / 3
    simp only [primeLogSum, Nat.floor_ofNat, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · -- B(4) = 3 log 2 / 4 + log 3 / 3
    rw [primePowerLogSum, Nat.floor_ofNat, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_two,
      vonMangoldt_three, vonMangoldt_four]
    push_cast
    ring
  · -- log 0! = 0
    simp

end MertensV3

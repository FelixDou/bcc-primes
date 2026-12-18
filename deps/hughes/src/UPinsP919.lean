import RoughPlan

/-!
Probe: a proof of `RoughPlan.UPins` (node n26), to measure its Lean price. Not a gate submission.
-/

open Finset

namespace P919U

/-! ## `u` and its pins (UPins) -/

/-- local factor of `u` at `p^k` -/
noncomputable def loc (Z : ℝ) (N p k : ℕ) : ℝ :=
  if (p : ℝ) ≤ Z ∨ p ∣ N then ((p : ℝ) ^ k)⁻¹ else -((p : ℝ) ^ k)⁻¹ / ((p : ℝ) - 1)

lemma u_eq (Z : ℝ) (N v : ℕ) (hv : v ≠ 0) :
    RoughPlan.u Z N v = ∏ p ∈ v.primeFactors, loc Z N p (v.factorization p) := by
  simp [RoughPlan.u, hv, loc]

lemma u_zero (Z : ℝ) (N : ℕ) : RoughPlan.u Z N 0 = 0 := by simp [RoughPlan.u]

lemma u_one (Z : ℝ) (N : ℕ) : RoughPlan.u Z N 1 = 1 := by simp [RoughPlan.u]

lemma u_prime_pow (Z : ℝ) (N p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) :
    RoughPlan.u Z N (p ^ j) = loc Z N p j := by
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [u_eq Z N _ hpj, Nat.primeFactors_prime_pow (by omega) hp, prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

lemma u_mul (Z : ℝ) (N a b : ℕ) (hab : Nat.Coprime a b) :
    RoughPlan.u Z N (a * b) = RoughPlan.u Z N a * RoughPlan.u Z N b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [u_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [u_zero]
  rw [u_eq Z N _ (mul_ne_zero ha hb), u_eq Z N _ ha, u_eq Z N _ hb,
    Nat.Coprime.primeFactors_mul hab, prod_union hab.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hpb : ¬ p ∣ b := fun h =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab hpa h)
    rw [Nat.factorization_mul_apply_of_coprime hab, Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
    have hpa : ¬ p ∣ a := fun h =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab h hpb)
    rw [Nat.factorization_mul_apply_of_coprime hab, Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]

theorem upins : RoughPlan.UPins := by
  refine ⟨fun Z N => ⟨u_zero Z N, u_one Z N⟩, fun Z N p j hp hj => u_prime_pow Z N p j hp hj,
    fun Z N a b hab => u_mul Z N a b hab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (3 : ℕ) = 3 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (9 : ℕ) = 3 ^ 2 by norm_num, u_prime_pow _ _ _ _ (by norm_num) (by norm_num)]
    simp only [loc]; norm_num
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, u_prime_pow _ _ _ _ (by norm_num) (by norm_num)]
    simp only [loc]; norm_num
  · rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, u_mul _ _ _ _ (by norm_num),
      u_prime_pow _ _ _ _ (by norm_num) (by norm_num), u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (3 : ℕ) = 3 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (3 : ℕ) = 3 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (5 : ℕ) = 5 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num
  · rw [show (2 : ℕ) = 2 ^ 1 by norm_num, u_prime_pow _ _ _ _ (by norm_num) le_rfl]
    simp only [loc]; norm_num

end P919U

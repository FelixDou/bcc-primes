import MsPlan

namespace MellinWork721
open Finset ArithmeticFunction
attribute [local instance] Classical.propDecidable

noncomputable def primeCut (P : ℕ → Prop) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if n = 0 then 0 else if ∀ p ∈ n.primeFactors, P p then 1 else 0, by simp⟩

theorem primeCut_apply (P : ℕ → Prop) (n : ℕ) (hn : n ≠ 0) :
    primeCut P n = if ∀ p ∈ n.primeFactors, P p then 1 else 0 := by
  classical
  simp [primeCut, hn]

theorem primeCut_one (P : ℕ → Prop) : primeCut P 1 = 1 := by
  classical
  rw [primeCut_apply P 1 one_ne_zero]
  simp

theorem primeCut_mult (P : ℕ → Prop) : (primeCut P).IsMultiplicative := by
  classical
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨primeCut_one P, ?_⟩
  intro m n hm hn _
  simp only [primeCut_apply P _ (mul_ne_zero hm hn), primeCut_apply P m hm,
    primeCut_apply P n hn, Nat.primeFactors_mul hm hn, forall_mem_union]
  split_ifs <;> simp_all

theorem primeCut_prime_pow (P : ℕ → Prop) (p k : ℕ) (hp : p.Prime) :
    primeCut P (p ^ (k + 1)) = if P p then 1 else 0 := by
  classical
  rw [primeCut_apply P _ (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow_succ,
    hp.primeFactors]
  simp

theorem mu_primeCut_prime_pow (P : ℕ → Prop) (p k : ℕ) (hp : p.Prime) :
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * primeCut P) (p ^ (k + 1)) =
      primeCut P (p ^ (k + 1)) - primeCut P (p ^ k) := by
  classical
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b =>
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) a * primeCut P b),
    Nat.sum_divisors_prime_pow hp]
  rw [sum_range_succ', sum_range_succ']
  have htail : ∑ i ∈ range k,
      ((ArithmeticFunction.moebius (p ^ (i + 1 + 1)) : ℤ) : ℝ) *
        primeCut P (p ^ (k + 1) / p ^ (i + 1 + 1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i + 1 + 1 ≠ 0)]
    simp
  simp only [Nat.zero_add, pow_zero, ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, one_mul, Nat.div_one, pow_one, ArithmeticFunction.moebius_apply_prime hp,
    Int.cast_neg, neg_mul, Int.cast_one]
  rw [htail]
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_left _ hp.pos]
  rw [hdiv]
  ring

theorem factor : ArcsMSPlan.Factor := by
  classical
  intro Z n
  let rough := primeCut (fun p => Z < (p : ℝ))
  let smooth := primeCut (fun p => (p : ℝ) ≤ Z)
  let μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  have hmul : ArithmeticFunction.pmul μ rough = μ * smooth := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
      (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (primeCut_mult _)) _
      (ArithmeticFunction.isMultiplicative_moebius.intCast.mul (primeCut_mult _))).mpr
    intro p k hp
    cases k with
    | zero => simp [ArithmeticFunction.pmul_apply, primeCut_one, rough, smooth, μ]
    | succ k =>
      rw [mu_primeCut_prime_pow _ _ _ hp]
      simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply]
      change ((ArithmeticFunction.moebius (p ^ (k + 1)) : ℤ) : ℝ) *
        primeCut (fun p => Z < (p : ℝ)) (p ^ (k + 1)) =
        primeCut (fun p => (p : ℝ) ≤ Z) (p ^ (k + 1)) -
          primeCut (fun p => (p : ℝ) ≤ Z) (p ^ k)
      rw [primeCut_prime_pow _ _ _ hp, primeCut_prime_pow _ _ _ hp,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k + 1 ≠ 0)]
      cases k with
      | zero =>
        simp only [zero_add, pow_zero, primeCut_one, ite_true]
        by_cases hZ : (p : ℝ) ≤ Z
        · simp [hZ, not_lt.mpr hZ]
        · simp [hZ, lt_of_not_ge hZ]
      | succ k =>
        rw [primeCut_prime_pow _ _ _ hp]
        have hk : k + 1 + 1 ≠ 1 := by omega
        simp [hk]
  by_cases hn : n = 0
  · subst n
    simp
  have hrough : rough n = ArcsMS.RZ Z n := by
    simp [rough, primeCut_apply _ _ hn, ArcsMS.RZ]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hmul
  rw [ArithmeticFunction.pmul_apply, hrough, mul_comm μ smooth,
    ArithmeticFunction.mul_apply] at h
  change ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ArcsMS.RZ Z n = _ at h
  rw [h]
  apply sum_congr rfl
  intro ak hak
  have ha0 : ak.1 ≠ 0 := by
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hak).1
    intro heq
    rw [heq, zero_mul] at hprod
    exact hn hprod.symm
  simp [smooth, μ, primeCut_apply _ _ ha0]

end MellinWork721

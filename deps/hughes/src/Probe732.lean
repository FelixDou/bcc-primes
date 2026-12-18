import MsPlan

namespace PrimProbe732
open Finset ArithmeticFunction
open scoped LSeries.notation
attribute [local instance] Classical.propDecidable

noncomputable def supp (q : ℕ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => if ∀ p ∈ n.primeFactors, p ∣ q then 1 else 0)

lemma supp_at {q n : ℕ} (hn : n ≠ 0) :
    supp q n = if ∀ p ∈ n.primeFactors, p ∣ q then 1 else 0 := by
  simp [supp, toArithmeticFunction, hn]

lemma supp_mult (q : ℕ) : (supp q).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · simp [supp, toArithmeticFunction]
  · intro m n hm hn hmn
    simp only [supp_at hm, supp_at hn, supp_at (mul_ne_zero hm hn),
      Nat.primeFactors_mul hm hn, forall_mem_union]
    split_ifs <;> simp_all


lemma supp_pow (q p k : ℕ) (hp : p.Prime) :
    supp q (p ^ k) = if k = 0 ∨ p ∣ q then 1 else 0 := by
  cases k with
  | zero => simp [supp, toArithmeticFunction]
  | succ k =>
    simp [supp_at (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow_succ,
      hp.primeFactors]

lemma mu_supp_pow (q p k : ℕ) (hp : p.Prime) :
    ((moebius : ArithmeticFunction ℂ) * supp q) (p ^ (k+1)) =
      supp q (p ^ (k+1)) - supp q (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => (moebius : ArithmeticFunction ℂ) a * supp q b),
    Nat.sum_divisors_prime_pow hp]
  let f : ℕ → ℂ := fun i => (moebius : ArithmeticFunction ℂ) (p^i) *
    supp q (p^(k+1) / p^i)
  change ∑ i ∈ range (k+1+1), f i = _
  have hsmall : ∑ i ∈ range (k+1+1), f i = ∑ i ∈ range 2, f i := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi hi₂
    have hii : 2 ≤ i := by simp only [mem_range] at hi₂; omega
    simp [f, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i ≠ 0),
      show i ≠ 1 by omega]
  rw [hsmall]
  simp only [sum_range_succ, sum_range_zero, zero_add, f, pow_zero,
    ArithmeticFunction.intCoe_apply, moebius_apply_one, Int.cast_one, one_mul,
    Nat.div_one, pow_one, moebius_apply_prime hp, Int.cast_neg, neg_mul]
  rw [show p^(k+1) / p = p^k by rw [pow_succ, Nat.mul_div_left _ hp.pos]]
  ring

lemma mu_supp (q : ℕ) :
    (moebius : ArithmeticFunction ℂ) * supp q =
      (moebius : ArithmeticFunction ℂ).pmul
        (toArithmeticFunction ((1 : DirichletCharacter ℂ q) ·)) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_moebius.intCast.mul (supp_mult q)) _
    (isMultiplicative_moebius.intCast.pmul
      (DirichletCharacter.isMultiplicative_toArithmeticFunction _))).mpr
  intro p k hp
  cases k with
  | zero =>
    simp only [pow_zero, ArithmeticFunction.mul_apply_one, ArithmeticFunction.pmul_apply]
    simp [supp, toArithmeticFunction]
  | succ k =>
    rw [mu_supp_pow q p k hp, supp_pow q p (k+1) hp, supp_pow q p k hp]
    rw [ArithmeticFunction.pmul_apply, ← DirichletCharacter.apply_eq_toArithmeticFunction_apply _ (pow_ne_zero _ hp.ne_zero), ArithmeticFunction.intCoe_apply]
    by_cases hd : p ∣ q
    · have hz : (1 : DirichletCharacter ℂ q) (p ^ (k+1) : ℕ) = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        exact (hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff (by omega : 0 < k+1) p q).mp hc)) hd
      rw [hz, mul_zero]
      simp only [hd, or_true, ite_true, sub_self]
    · have hc : (p^(k+1)).Coprime q := (hp.coprime_iff_not_dvd.mpr hd).pow_left _
      have ho : (1 : DirichletCharacter ℂ q) (p ^ (k+1) : ℕ) = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)
      rw [ho, mul_one, moebius_apply_prime_pow hp (by omega : k+1 ≠ 0)]
      cases k <;> simp [hd]

lemma primitive_times_principal {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ.primitiveCharacter n * (1 : DirichletCharacter ℂ q) n = χ n := by
  by_cases hc : n.Coprime q
  · have hi : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have he := χ.primitiveCharacter_apply_of_isCoprime hi
    simpa [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc)] using he
  · have hnu : ¬ IsUnit (n : ZMod q) := by simpa only [ZMod.isUnit_iff_coprime] using hc
    rw [MulChar.map_nonunit _ hnu, MulChar.map_nonunit _ hnu, mul_zero]

lemma convolution (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ((moebius n : ℤ) : ℂ) * χ n =
      ∑ ak ∈ n.divisorsAntidiagonal,
        (if ∀ p ∈ ak.1.primeFactors, p ∣ q then χ.primitiveCharacter ak.1 else 0) *
          (((moebius ak.2 : ℤ) : ℂ) * χ.primitiveCharacter ak.2) := by
  have hc := congrArg (fun f : ArithmeticFunction ℂ => f n) (mu_supp q)
  by_cases hn : n = 0
  · subst n; simp
  have hprod : ∀ ak ∈ n.divisorsAntidiagonal,
      χ.primitiveCharacter ak.1 * χ.primitiveCharacter ak.2 = χ.primitiveCharacter n := by
    intro ak hak
    rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hak).1]
  rw [← primitive_times_principal χ n]
  calc
    ((moebius n : ℤ) : ℂ) * (χ.primitiveCharacter n * (1 : DirichletCharacter ℂ q) n) =
        χ.primitiveCharacter n * (((moebius : ArithmeticFunction ℂ) * supp q) n) := by
      rw [hc, ArithmeticFunction.pmul_apply]; simp [toArithmeticFunction, hn]; ring
    _ = ∑ ak ∈ n.divisorsAntidiagonal,
        (if ∀ p ∈ ak.1.primeFactors, p ∣ q then χ.primitiveCharacter ak.1 else 0) *
          (((moebius ak.2 : ℤ) : ℂ) * χ.primitiveCharacter ak.2) := by
      rw [mul_comm (moebius : ArithmeticFunction ℂ) (supp q), mul_apply, mul_sum]
      apply sum_congr rfl
      intro ak hak
      rw [supp_at (Nat.ne_zero_of_mem_divisorsAntidiagonal hak).1]
      by_cases hs : ∀ p ∈ ak.1.primeFactors, p ∣ q
      · simp only [if_pos hs, one_mul, ArithmeticFunction.intCoe_apply]
        rw [← hprod ak hak]; ring
      · simp only [if_neg hs, mul_zero, zero_mul]

end PrimProbe732

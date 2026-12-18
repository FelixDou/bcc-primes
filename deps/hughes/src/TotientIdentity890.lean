import TotientSummable890
import Certificates890

namespace Price890

open Finset ArithmeticFunction

noncomputable def kernelAF : ArithmeticFunction ℝ :=
  ⟨totientKernel, by simp [totientKernel]⟩
noncomputable def invNatAF : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n : ℝ), by simp⟩
noncomputable def invPhiAF : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n.totient : ℝ), by simp⟩

@[simp] lemma kernelAF_apply (n : ℕ) : kernelAF n = totientKernel n := rfl
@[simp] lemma invNatAF_apply (n : ℕ) : invNatAF n = 1 / (n : ℝ) := rfl
@[simp] lemma invPhiAF_apply (n : ℕ) : invPhiAF n = 1 / (n.totient : ℝ) := rfl

lemma kernelAF_multiplicative : kernelAF.IsMultiplicative := by
  constructor
  · norm_num [totientKernel]
  · intro m n hmn
    simp only [kernelAF_apply, totientKernel,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
      Nat.totient_mul hmn, Nat.cast_mul, Int.cast_mul, mul_pow,
      div_eq_mul_inv, mul_inv_rev]
    ring

lemma invNatAF_multiplicative : invNatAF.IsMultiplicative := by
  constructor
  · norm_num
  · intro m n hmn
    simp [div_eq_mul_inv, mul_comm]

lemma invPhiAF_multiplicative : invPhiAF.IsMultiplicative := by
  constructor
  · norm_num
  · intro m n hmn
    simp [Nat.totient_mul hmn, div_eq_mul_inv, mul_comm]

lemma kernel_prime_high (p j : ℕ) (hp : p.Prime) : kernelAF (p ^ (j + 2)) = 0 := by
  simp only [kernelAF_apply, totientKernel]
  rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
  simp

lemma kernel_convolution : kernelAF * invNatAF = invPhiAF := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (kernelAF_multiplicative.mul invNatAF_multiplicative) _ invPhiAF_multiplicative).mpr
  intro p k hp
  cases k with
  | zero => simp [totientKernel]
  | succ k =>
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => kernelAF a * invNatAF b),
      Nat.sum_divisors_prime_pow hp]
    rw [sum_range_succ', sum_range_succ']
    have htail : ∑ i ∈ range k,
        kernelAF (p ^ (i + 1 + 1)) * invNatAF (p ^ (k + 1) / p ^ (i + 1 + 1)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [show i + 1 + 1 = i + 2 by omega, kernel_prime_high p i hp, zero_mul]
    rw [htail]
    simp only [Nat.pow_zero, Nat.pow_one, Nat.div_one, zero_add,
      kernelAF_apply, invNatAF_apply, invPhiAF_apply, totientKernel,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      Nat.totient_one, Nat.totient_prime hp, Nat.totient_prime_pow_succ hp]
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hdiv]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpR1 : (p : ℝ) - 1 ≠ 0 := by
      have h : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      linarith
    have hx : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ hpR
    push_cast
    rw [Nat.cast_sub hp.one_lt.le]
    push_cast
    rw [pow_succ]
    simpa [add_comm, mul_comm, pow_succ] using
      primeReciprocalCertificate (p : ℝ) ((p : ℝ) ^ k) hpR hpR1 hx

lemma rangeSuccSum (Q : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range Q, f (j + 1) = ∑ n ∈ Ioc 0 Q, f n := by
  apply sum_bij (fun (j : ℕ) _ => j + 1)
  · intro j hj
    simp only [mem_range, mem_Ioc] at hj ⊢
    omega
  · intro i hi j hj hij
    omega
  · intro n hn
    simp only [mem_Ioc] at hn
    refine ⟨n - 1, ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro j hj
    rfl

lemma harmonic_as_Ioc (Q : ℕ) :
    (harmonic Q : ℝ) = ∑ n ∈ Ioc 0 Q, invNatAF n := by
  simpa [harmonic, invNatAF_apply, one_div] using
    rangeSuccSum Q (fun n => (n : ℝ)⁻¹)

lemma totientConvolution : TotientConvolution := by
  intro Q
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum kernelAF invNatAF Q
  rw [kernel_convolution] at h
  simp only [kernelAF_apply, invPhiAF_apply, ← harmonic_as_Ioc] at h
  have heq : Ioc 0 Q = Icc 1 Q := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [heq] at h
  convert h using 1
  rw [← heq]
  exact rangeSuccSum Q (fun n => 1 / (n.totient : ℝ))

theorem totientLog : TypeIPlan.TotientLog := totientLog_of_identity totientConvolution

end Price890

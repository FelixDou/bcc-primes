import Probe732
namespace PrimProbe732
open Finset
lemma convolution_prefix_nat (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, ∑ ak ∈ n.divisorsAntidiagonal, F ak.1 ak.2 =
      ∑ a ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / a), F a k := by
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun z _ => ⟨z.2.1, z.2.2⟩)
  · intro z hz
    obtain ⟨hzN, hzdiv⟩ := mem_sigma.mp hz
    obtain ⟨heq, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hzdiv
    obtain ⟨ha, hk⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hzdiv
    have ha1 : 1 ≤ z.2.1 := Nat.one_le_iff_ne_zero.mpr ha
    have hk1 : 1 ≤ z.2.2 := Nat.one_le_iff_ne_zero.mpr hk
    apply mem_sigma.mpr
    constructor
    · apply mem_Icc.mpr
      exact ⟨ha1, (Nat.le_mul_of_pos_right _ hk1).trans (heq ▸ (mem_Icc.mp hzN).2)⟩
    · apply mem_Icc.mpr
      exact ⟨hk1, (Nat.le_div_iff_mul_le ha1).mpr (by simpa [mul_comm, heq] using (mem_Icc.mp hzN).2)⟩
  · intro z hz w hw heq
    have hp : z.2 = w.2 := by
      have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg (fun z : (_ : ℕ) × ℕ => z.2) heq
      exact Prod.ext hfst hsnd
    have hzprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hz).2).1
    have hwprod := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hw).2).1
    have hn : z.1 = w.1 := by rw [← hzprod, ← hwprod, hp]
    exact Sigma.ext hn (heq_of_eq hp)
  · intro z hz
    obtain ⟨ha, hk⟩ := mem_sigma.mp hz
    have ha1 := (mem_Icc.mp ha).1
    have hk1 := (mem_Icc.mp hk).1
    have hprod : z.1 * z.2 ≤ N := by
      have := (Nat.le_div_iff_mul_le ha1).mp (mem_Icc.mp hk).2
      simpa [mul_comm] using this
    refine ⟨⟨z.1*z.2, (z.1,z.2)⟩, ?_, rfl⟩
    apply mem_sigma.mpr
    constructor
    · exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hk1, hprod⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (Nat.mul_pos ha1 hk1)⟩
  · intro z hz; rfl

lemma summatory (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n =
      ∑ a ∈ Icc 1 ⌊x⌋₊,
        (if ∀ p ∈ a.primeFactors, p ∣ q then χ.primitiveCharacter a else 0) *
          ∑ k ∈ Icc 1 ⌊x/(a:ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ.primitiveCharacter k := by
  simp_rw [convolution q χ]
  rw [convolution_prefix_nat _ (fun a k => (if ∀ p ∈ a.primeFactors, p ∣ q then χ.primitiveCharacter a else 0) * (((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ.primitiveCharacter k))]
  apply sum_congr rfl
  intro a ha
  rw [Nat.floor_div_natCast, mul_sum]

end PrimProbe732

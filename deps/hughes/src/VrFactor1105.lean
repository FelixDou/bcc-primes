import VrFinite1105

namespace VrFactor1105

open Finset Cof2Plan VrFinite1105

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cut_rough_support (U z : ℝ) (f : ℕ → ℝ) (d : ℕ)
    (hd : ((if (d : ℝ) ≤ U then f d * ArcsMS.RZ z d else 0 : ℝ) : ℂ) ≠ 0) :
    d ≤ ⌊U⌋₊ ∧ ∀ p ∈ d.primeFactors, z < (p : ℝ) := by
  have hdU : (d : ℝ) ≤ U := by
    by_contra h
    simp [h] at hd
  have hz : ArcsMS.RZ z d ≠ 0 := by
    intro h
    simp [hdU, h] at hd
  refine ⟨(Nat.le_floor_iff ((Nat.cast_nonneg d).trans hdU)).mpr hdU, ?_⟩
  by_contra h
  exact hz (by rw [ArcsMS.RZ, if_neg h])

theorem factor_at_one (x κ : ℝ) (fa : ℕ) (ν : ℤ) (r N : ℕ)
    (hx : 1 ≤ x) (hr1 : 1 ≤ r) (hrz : (r : ℝ) ≤ Rough.Zc x κ) :
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1a x κ fa ν y : ℝ) : ℂ)) r N =
        ((Rough.Dsum x κ N : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N ∧
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1 x κ fa ν y : ℝ) : ℂ)) r N =
        ((Rough.Esum x κ N : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N ∧
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W2 x κ fa ν y : ℝ) : ℂ)) r N =
        (((∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
            ∑ l ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun l : ℕ => Nat.Coprime l N),
              mu d * ArcsMS.RZ (Rough.Zc x κ) d * ArithmeticFunction.vonMangoldt l *
                ArcsMS.RZ (Rough.Zc x κ) l / ((d * l).totient : ℝ)) : ℝ) : ℂ) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N := by
  classical
  let U : ℝ := x ^ (1 / 5 : ℝ)
  let z : ℝ := Rough.Zc x κ
  let m : ℕ := ⌊U⌋₊
  let E : ℕ := ⌊x ^ (1 / 100 : ℝ)⌋₊
  let Q : ℕ := ⌊x ^ (9 / 20 : ℝ)⌋₊
  let a : ArithmeticFunction ℂ := ⟨fun d =>
    ((if (d : ℝ) ≤ U then mu d * ArcsMS.RZ z d else 0 : ℝ) : ℂ), by simp [mu]⟩
  let c : ArithmeticFunction ℂ := ⟨fun l =>
    ((if (l : ℝ) ≤ U then ArithmeticFunction.vonMangoldt l * ArcsMS.RZ z l else 0 : ℝ) : ℂ), by simp⟩
  let al : ArithmeticFunction ℂ := ⟨fun d => -a d * (Real.log (d : ℝ) : ℂ), by simp⟩
  let b : ArithmeticFunction ℂ := ⟨fun e => ((muE x fa ν z e : ℝ) : ℂ), by simp [muE, mu]⟩
  have hm : 1 ≤ m := (Nat.le_floor_iff (Real.rpow_nonneg (by linarith : 0 ≤ x) _)).mpr
    (by simpa [U] using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 5))
  have hbound : m ^ 2 * E ≤ Q := cutoff x hx
  have hpair : m * E ≤ Q := (Nat.mul_le_mul_right E (by nlinarith : m ≤ m ^ 2)).trans hbound
  have ha : ∀ d, a d ≠ 0 → d ≤ m := by
    intro d hd
    exact (cut_rough_support U z mu d hd).1
  have hc : ∀ l, c l ≠ 0 → l ≤ m := by
    intro l hl
    exact (cut_rough_support U z ArithmeticFunction.vonMangoldt l hl).1
  have hap : ∀ d, a d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ) := by
    intro d hd
    exact (cut_rough_support U z mu d hd).2
  have hcp : ∀ l, c l ≠ 0 → ∀ p ∈ l.primeFactors, z < (p : ℝ) := by
    intro l hl
    exact (cut_rough_support U z ArithmeticFunction.vonMangoldt l hl).2
  have hal_a : ∀ d, al d ≠ 0 → a d ≠ 0 := by
    intro d hd h
    simp [al, h] at hd
  have hal : ∀ d, al d ≠ 0 → d ≤ m := fun d hd => ha d (hal_a d hd)
  have halp : ∀ d, al d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ) :=
    fun d hd => hap d (hal_a d hd)
  have hbprop : ∀ e, b e ≠ 0 → Pfr fa ν z e ∧ e ≤ E := by
    intro e he
    by_cases h : Pfr fa ν z e ∧ (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
    · exact ⟨h.1, (Nat.le_floor_iff (Real.rpow_nonneg (by linarith : 0 ≤ x) _)).mpr h.2⟩
    · exact False.elim (he (by change ((muE x fa ν z e : ℝ) : ℂ) = 0; rw [muE, if_neg h]; rfl))
  have hb : ∀ e, b e ≠ 0 → e ≤ E := fun e he => (hbprop e he).2
  have hbp : ∀ e, b e ≠ 0 → ∀ p ∈ e.primeFactors, (p : ℝ) ≤ z :=
    fun e he => (hbprop e he).1.2.2
  have hrp : ∀ p ∈ r.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    exact (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)).trans hrz
  have pair_cop (v : ArithmeticFunction ℂ)
      (hv : ∀ d, v d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ)) :
      (∀ d e, 1 ≤ d → 1 ≤ e → v d ≠ 0 → b e ≠ 0 → Nat.Coprime d e) ∧
      (∀ d, 1 ≤ d → v d ≠ 0 → Nat.Coprime d r) := by
    constructor
    · intro d e hd he hvd hbe
      exact separated_primes_coprime z d e (by omega) (by omega) (hv d hvd) (hbp e hbe)
    · intro d hd hvd
      exact separated_primes_coprime z d r (by omega) (by omega) (hv d hvd) hrp
  have hWa : ∀ y, ((W1a x κ fa ν y : ℝ) : ℂ) = (a * b) y := by
    intro y
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => a d * b e)]
    simp only [W1a, Complex.ofReal_sum, Complex.ofReal_mul]
    apply sum_congr rfl
    intro d hd
    rfl
  have hWl : ∀ y, ((W1 x κ fa ν y : ℝ) : ℂ) = (al * b) y := by
    intro y
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => al d * b e)]
    simp only [W1, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, sum_neg_distrib]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    dsimp [al, a, b, U, z]
    split_ifs <;> push_cast <;> ring
  have hWc : ∀ y, ((W2 x κ fa ν y : ℝ) : ℂ) = ((a * c) * b) y := by
    intro y
    rw [mul_assoc, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d e => a d * (c * b) e)]
    simp_rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun l e => c l * b e)]
    simp only [W2, Complex.ofReal_sum, Complex.ofReal_mul]
    rfl
  have hdU : ∀ d ∈ Icc 1 m, (d : ℝ) ≤ U := by
    intro d hd
    exact (Nat.le_floor_iff (Real.rpow_nonneg (by linarith : 0 ≤ x) _)).mp (mem_Icc.mp hd).2
  have hDa : (∑ d ∈ (Icc 1 m).filter (fun d => Nat.Coprime d N), a d / (d.totient : ℂ)) =
      ((Rough.Dsum x κ N : ℝ) : ℂ) := by
    simp only [Rough.Dsum, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    apply sum_congr rfl
    intro d hd
    simp [a, hdU d (mem_filter.mp hd).1, z, mu, mul_comm]
  have hDl : (∑ d ∈ (Icc 1 m).filter (fun d => Nat.Coprime d N), al d / (d.totient : ℂ)) =
      ((Rough.Esum x κ N : ℝ) : ℂ) := by
    simp only [Rough.Esum, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    simp [al, a, hdU d (mem_filter.mp hd).1, z, mu]
    ring
  let J : ℝ := ∑ d ∈ (Icc 1 m).filter (fun d => Nat.Coprime d N),
    ∑ l ∈ (Icc 1 m).filter (fun l => Nat.Coprime l N),
      mu d * ArcsMS.RZ z d * ArithmeticFunction.vonMangoldt l * ArcsMS.RZ z l / ((d * l).totient : ℝ)
  have hDac : (∑ d ∈ (Icc 1 (m ^ 2)).filter (fun d => Nat.Coprime d N),
      (a * c) d / (d.totient : ℂ)) = (J : ℂ) := by
    let v : ℕ → ℂ := fun y => if Nat.Coprime y N then (y.totient : ℂ)⁻¹ else 0
    calc
      _ = ∑ y ∈ Icc 1 (m ^ 2), (∑ p ∈ y.divisorsAntidiagonal, a p.1 * c p.2) * v y := by
        simp [ArithmeticFunction.mul_apply, v, sum_filter, mul_ite, div_eq_mul_inv]
      _ = ∑ d ∈ Icc 1 m, ∑ l ∈ Icc 1 m, a d * c l * v (d * l) :=
        weighted_convolution (m ^ 2) m m (by nlinarith) a c v ha hc
      _ = (J : ℂ) := by
        simp only [J, sum_filter, apply_ite, Complex.ofReal_zero, Complex.ofReal_sum,
          Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
        apply sum_congr rfl
        intro d hd
        by_cases hdN : Nat.Coprime d N
        · simp only [if_pos hdN]
          apply sum_congr rfl
          intro l hl
          simp only [v, Nat.coprime_mul_iff_left, hdN, true_and]
          by_cases hlN : Nat.Coprime l N
          · simp [hlN, a, c, hdU d hd, hdU l hl]
            split_ifs <;> simp_all <;> ring
          · simp [hlN]
        · simp only [if_neg hdN]
          apply sum_eq_zero
          intro l hl
          simp [v, Nat.coprime_mul_iff_left, hdN]
  have hVa := vr_convolution Q m E r N hm hpair a b ha hb (pair_cop a hap).1 (pair_cop a hap).2
  have hVl := vr_convolution Q m E r N hm hpair al b hal hb (pair_cop al halp).1 (pair_cop al halp).2
  have hac := convolution_support m m a c ha hc
  have hacp := convolution_rough z a c hap hcp
  have hVc := vr_convolution Q (m ^ 2) E r N (by nlinarith) hbound (fun d => (a * c) d) b
    (by simpa [pow_two] using hac) hb (pair_cop (a * c) hacp).1 (pair_cop (a * c) hacp).2
  rw [hDa] at hVa
  rw [hDl] at hVl
  rw [hDac] at hVc
  simp_rw [← ArithmeticFunction.mul_apply] at hVa hVl hVc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hWa, b, ArithmeticFunction.coe_mk, Q, z] using hVa
  · simpa only [hWl, b, ArithmeticFunction.coe_mk, Q, z] using hVl
  · simpa only [hWc, b, ArithmeticFunction.coe_mk, Q, J, m, U, z] using hVc

theorem vrFactor : Cof2VrB.VrFactor := by
  refine ⟨1, ?_⟩
  intro x hx κ fa ν r N hr hrz hN
  exact factor_at_one x κ fa ν r N hx hr hrz


end VrFactor1105

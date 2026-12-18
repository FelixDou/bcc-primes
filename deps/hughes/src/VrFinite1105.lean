import Cof2VrB

namespace VrFinite1105

open Finset

theorem weighted_convolution (Q D E : ℕ) (hDE : D * E ≤ Q)
    (a b c : ℕ → ℂ)
    (ha : ∀ d, a d ≠ 0 → d ≤ D) (hb : ∀ e, b e ≠ 0 → e ≤ E) :
    (∑ y ∈ Icc 1 Q, (∑ p ∈ y.divisorsAntidiagonal, a p.1 * b p.2) * c y) =
      ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 E, a d * b e * c (d * e) := by
  classical
  simp_rw [sum_mul]
  rw [sum_sigma', ← sum_product']
  refine sum_bij_ne_zero (fun p _ _ => p.2) ?_ ?_ ?_ ?_
  · intro p hp hn
    rcases mem_sigma.mp hp with ⟨hy, hp⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hprod, hpos⟩
    have hp0 : p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 := mul_ne_zero_iff.mp (hprod.symm ▸ hpos)
    have hab : a p.2.1 ≠ 0 ∧ b p.2.2 ≠ 0 := (mul_ne_zero_iff.mp hn).1 |> mul_ne_zero_iff.mp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp0.1, ha _ hab.1⟩,
      mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp0.2, hb _ hab.2⟩⟩
  · intro p hp hn q hq hm heq
    rcases mem_sigma.mp hp with ⟨_, hp⟩
    rcases mem_sigma.mp hq with ⟨_, hq⟩
    have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hq' := (Nat.mem_divisorsAntidiagonal.mp hq).1
    have hy : p.1 = q.1 := by rw [← hp', ← hq', heq]
    cases p; cases q
    simp_all
  · intro p hp hn
    rcases mem_product.mp hp with ⟨hd, he⟩
    rcases mem_Icc.mp hd with ⟨hd1, hdD⟩
    rcases mem_Icc.mp he with ⟨he1, heE⟩
    have hp1 : 1 ≤ p.1 * p.2 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have hpQ : p.1 * p.2 ≤ Q := (Nat.mul_le_mul hdD heE).trans hDE
    refine ⟨⟨p.1 * p.2, p⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp1, hpQ⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,
        show p.1 * p.2 ≠ 0 from Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hp1)⟩⟩, hn, rfl⟩
  · intro p hp hn
    rw [(Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1]

theorem separated_primes_coprime (z : ℝ) (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0)
    (hdp : ∀ p ∈ d.primeFactors, z < (p : ℝ))
    (hep : ∀ p ∈ e.primeFactors, (p : ℝ) ≤ z) : Nat.Coprime d e := by
  by_contra h
  obtain ⟨p, hp, hpd, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge (hep p (hp.mem_primeFactors hpe he)))
    (hdp p (hp.mem_primeFactors hpd hd))

theorem vr_truncate (Q E r N : ℕ) (hEQ : E ≤ Q) (b : ℕ → ℂ)
    (hb : ∀ e, b e ≠ 0 → e ≤ E) : TypeI.Vr Q b r N = TypeI.Vr E b r N := by
  classical
  unfold TypeI.Vr
  symm
  apply sum_subset
  · intro e he
    rcases mem_filter.mp he with ⟨he, hp⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2.trans hEQ⟩, hp⟩
  · intro e he hn
    have heE : E < e := by
      by_contra hh
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp he).1).1, by omega⟩,
        (mem_filter.mp he).2⟩)
    have hb0 : b e = 0 := by
      by_contra hb0
      exact (not_le_of_gt heE) (hb e hb0)
    simp [hb0]

theorem vr_convolution (Q D E r N : ℕ) (hD : 1 ≤ D) (hDE : D * E ≤ Q)
    (a b : ℕ → ℂ)
    (ha : ∀ d, a d ≠ 0 → d ≤ D) (hb : ∀ e, b e ≠ 0 → e ≤ E)
    (hcop : ∀ d e, 1 ≤ d → 1 ≤ e → a d ≠ 0 → b e ≠ 0 → Nat.Coprime d e)
    (hr : ∀ d, 1 ≤ d → a d ≠ 0 → Nat.Coprime d r) :
    TypeI.Vr Q (fun y => ∑ p ∈ y.divisorsAntidiagonal, a p.1 * b p.2) r N =
      (∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d N), a d / (d.totient : ℂ)) *
        TypeI.Vr Q b r N := by
  classical
  let c : ℕ → ℂ := fun y => if r ∣ y ∧ Nat.Coprime y N then (y.totient : ℂ)⁻¹ else 0
  have hleft : TypeI.Vr Q (fun y => ∑ p ∈ y.divisorsAntidiagonal, a p.1 * b p.2) r N =
      ∑ y ∈ Icc 1 Q, (∑ p ∈ y.divisorsAntidiagonal, a p.1 * b p.2) * c y := by
    simp [TypeI.Vr, c, sum_filter, mul_ite, div_eq_mul_inv]
  rw [hleft, weighted_convolution Q D E hDE a b c ha hb]
  rw [vr_truncate Q E r N (by nlinarith) b hb]
  simp only [TypeI.Vr, sum_filter, div_eq_mul_inv]
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  by_cases had : a d = 0
  · simp [had]
  by_cases hbe : b e = 0
  · simp [hbe]
  have hd1 := (mem_Icc.mp hd).1
  have he1 := (mem_Icc.mp he).1
  have hde := hcop d e hd1 he1 had hbe
  have hrd := (hr d hd1 had).symm.dvd_mul_left (n := e)
  have hphi : ((d * e).totient : ℂ) = (d.totient : ℂ) * (e.totient : ℂ) := by
    rw [Nat.totient_mul hde, Nat.cast_mul]
  simp only [c, hrd, Nat.coprime_mul_iff_left, hphi, mul_inv_rev]
  split_ifs <;> simp_all <;> ring

theorem convolution_support (D E : ℕ) (a b : ArithmeticFunction ℂ)
    (ha : ∀ d, a d ≠ 0 → d ≤ D) (hb : ∀ e, b e ≠ 0 → e ≤ E)
    (n : ℕ) (hn : (a * b) n ≠ 0) : n ≤ D * E := by
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨p, hp, hab⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← hprod]
  exact Nat.mul_le_mul (ha _ (mul_ne_zero_iff.mp hab).1) (hb _ (mul_ne_zero_iff.mp hab).2)

theorem convolution_rough (z : ℝ) (a b : ArithmeticFunction ℂ)
    (ha : ∀ d, a d ≠ 0 → ∀ p ∈ d.primeFactors, z < (p : ℝ))
    (hb : ∀ e, b e ≠ 0 → ∀ p ∈ e.primeFactors, z < (p : ℝ))
    (n : ℕ) (hn : (a * b) n ≠ 0) : ∀ p ∈ n.primeFactors, z < (p : ℝ) := by
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨q, hq, hab⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hq).1
  have hq0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hq
  intro p hp
  rw [← hprod, Nat.primeFactors_mul hq0.1 hq0.2] at hp
  rcases mem_union.mp hp with hp | hp
  · exact ha q.1 (mul_ne_zero_iff.mp hab).1 p hp
  · exact hb q.2 (mul_ne_zero_iff.mp hab).2 p hp

theorem cutoff (x : ℝ) (hx : 1 ≤ x) :
    ⌊x ^ (1 / 5 : ℝ)⌋₊ ^ 2 * ⌊x ^ (1 / 100 : ℝ)⌋₊ ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := by
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  apply (Nat.le_floor_iff (Real.rpow_nonneg hxp.le _)).mpr
  push_cast
  calc
    (⌊x ^ (1 / 5 : ℝ)⌋₊ : ℝ) ^ 2 * (⌊x ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤
        (x ^ (1 / 5 : ℝ)) ^ 2 * x ^ (1 / 100 : ℝ) := by
      gcongr
      · exact Nat.floor_le (Real.rpow_nonneg hxp.le _)
      · exact Nat.floor_le (Real.rpow_nonneg hxp.le _)
    _ = x ^ (41 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
      norm_num
    _ ≤ x ^ (9 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

end VrFinite1105

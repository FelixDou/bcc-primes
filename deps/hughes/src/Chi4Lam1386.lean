import Chi4Alt1386

namespace Chi4Lam1386
open Finset Chi4Alt1386

lemma c_mul (d m : ℕ) : c (d*m) = c d * c m := by
  unfold c
  rw [Nat.cast_mul, map_mul, Int.cast_mul]

lemma c_abs (d : ℕ) : |c d| ≤ 1 := by
  unfold c
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

noncomputable def a : ArithmeticFunction ℝ :=
  ⟨fun n => c n * ArithmeticFunction.vonMangoldt n / (n:ℝ), by simp⟩
noncomputable def b : ArithmeticFunction ℝ :=
  ⟨fun n => c n / (n:ℝ), by simp⟩

lemma conv (n : ℕ) : (a*b) n = c n * Real.log n / (n:ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc
    (∑ z ∈ n.divisorsAntidiagonal, a z.1 * b z.2) =
        ∑ z ∈ n.divisorsAntidiagonal, (c n / (n:ℝ)) * ArithmeticFunction.vonMangoldt z.1 := by
      apply sum_congr rfl
      intro z hz
      have hp := (Nat.mem_divisorsAntidiagonal.mp hz).1
      change (c z.1 * ArithmeticFunction.vonMangoldt z.1 / (z.1:ℝ)) * (c z.2 / (z.2:ℝ)) = _
      rw [← hp, c_mul, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = c n / (n:ℝ) * Real.log n := by
      rw [← mul_sum, Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.vonMangoldt d),
        ArithmeticFunction.vonMangoldt_sum]
    _ = _ := by ring

lemma icc_eq_ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  simpa using Icc_add_one_left_eq_Ioc (0:ℕ) N

lemma conv_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)) =
      ∑ d ∈ Icc 1 N, a d * ∑ m ∈ Icc 1 (N/d), b m := by
  simp_rw [icc_eq_ioc]
  rw [← ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  exact sum_congr rfl (fun n _ => (conv n).symm)

lemma error_bound (L : ℝ)
    (hrec : ∀ z : ℝ, 1 ≤ z → |∑ m ∈ Icc 1 ⌊z⌋₊, c m / (m:ℝ) - L| ≤ 1/z)
    (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)| ≤ Real.log 4 + 4 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ ∑ d ∈ Icc 1 N, |a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d / (N:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd1 := (mem_Icc.mp hd).1
      have hdN := (mem_Icc.mp hd).2
      have hdr : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hdNr : (d:ℝ) ≤ N := by exact_mod_cast hdN
      have hz : 1 ≤ (N:ℝ)/(d:ℝ) := (one_le_div hdr).mpr hdNr
      have hr := hrec ((N:ℝ)/(d:ℝ)) hz
      rw [Nat.floor_div_natCast, Nat.floor_natCast, one_div_div] at hr
      change |(∑ m ∈ Icc 1 (N/d), b m) - L| ≤ (d:ℝ)/(N:ℝ) at hr
      have ha : |a d| ≤ ArithmeticFunction.vonMangoldt d / (d:ℝ) := by
        change |c d * ArithmeticFunction.vonMangoldt d / (d:ℝ)| ≤ _
        rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_pos hdr]
        exact div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_right (c_abs d) ArithmeticFunction.vonMangoldt_nonneg)
          hdr.le
      rw [abs_mul]
      calc
        _ ≤ (ArithmeticFunction.vonMangoldt d / (d:ℝ)) * ((d:ℝ)/(N:ℝ)) :=
          mul_le_mul ha hr (abs_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdr.le)
        _ = _ := by field_simp [ne_of_gt hdr, ne_of_gt hNr]
    _ = Chebyshev.psi (N:ℝ) / (N:ℝ) := by
      rw [← sum_div]
      congr 1
      simp only [Chebyshev.psi, Nat.floor_natCast, icc_eq_ioc]
    _ ≤ Real.log 4 + 4 := by
      apply (div_le_iff₀ hNr).mpr
      exact Chebyshev.psi_le_const_mul_self hNr.le

theorem main (hrec : SqTwistPlan.Chi4Recip) (hlog : SqTwistPlan.Chi4Log) :
    SqTwistPlan.Chi4Lam := by
  obtain ⟨L,hL,hrec⟩ := hrec
  have hLp : 0 < L := by linarith
  have hK : 0 ≤ Real.log 4 + 4 := by positivity
  refine ⟨(3/2:ℝ)*(5+Real.log 4), by positivity, ?_⟩
  intro N
  by_cases hN : N = 0
  · subst N
    simp
    positivity
  have hN1 : 1 ≤ N := by omega
  have he := error_bound L hrec N hN1
  have ht := hlog N
  change |∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)| ≤ 1 at ht
  let S := ∑ n ∈ Icc 1 N, a n
  let E := ∑ d ∈ Icc 1 N, a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)
  have hid : L*S = (∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)) - E := by
    rw [conv_sum]
    dsimp [S,E]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    ring
  have hb : L*|S| ≤ 5+Real.log 4 := by
    rw [← abs_of_pos hLp, ← abs_mul, hid]
    exact (abs_sub _ _).trans (by dsimp [E]; linarith)
  have hs : 0 ≤ |S| := abs_nonneg S
  change |S| ≤ _
  have hlow := mul_le_mul_of_nonneg_right hL hs
  nlinarith [hlow]

end Chi4Lam1386

import F993CorrectionCover
import F993CorrectionTail
noncomputable section
open Classical Finset Real CofTypeI959 F993Mean
namespace F993CorrectionB

theorem correction_le (x κ : ℝ) (N : ℕ) (hZ : 2 ≤ Rough.Zc x κ) :
    |pairCorrection x κ N| ≤
      8*(∑ d ∈ Icc 1 ⌊x^(1/5 : ℝ)⌋₊, rho d)^2/Rough.Zc x κ := by
  let M := ⌊x^(1/5 : ℝ)⌋₊
  let P := (Icc 1 M).filter (fun p : ℕ => p.Prime ∧ Rough.Zc x κ < (p : ℝ))
  let S := ∑ d ∈ Icc 1 M, rho d
  have hSq (p : ℕ) (hp : p ∈ P) :
      (∑ d ∈ (Icc 1 M).filter (fun d => Squarefree d ∧ p ∣ d),rho d)^2 ≤
        (S/((p : ℝ)-1))^2 := by
    apply pow_le_pow_left₀ _ (F993CorrectionA.multiples_bound M p (mem_filter.mp hp).2.1) 2
    apply sum_nonneg
    intro d hd
    unfold rho
    positivity
  unfold pairCorrection
  calc
    _ ≤ ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        |if Nat.Coprime (d*e) N then
          CofPlan.aU x κ d*CofPlan.aU x κ e/((d.totient : ℝ)*e.totient)*
            (((d.gcd e).totient : ℝ)/(d.gcd e : ℝ)-1) else 0| := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro d hd
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 M, ∑ p ∈ P,
        if Squarefree d ∧ p ∣ d ∧ Squarefree e ∧ p ∣ e then rho d*rho e else 0 := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      exact cover x κ M N d e hd he
    _ = ∑ d ∈ Icc 1 M, ∑ p ∈ P, ∑ e ∈ Icc 1 M,
        if Squarefree d ∧ p ∣ d ∧ Squarefree e ∧ p ∣ e then rho d*rho e else 0 := by
      apply sum_congr rfl
      intro d hd
      exact sum_comm
    _ = ∑ p ∈ P, ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        if Squarefree d ∧ p ∣ d ∧ Squarefree e ∧ p ∣ e then rho d*rho e else 0 := sum_comm
    _ = ∑ p ∈ P,
        (∑ d ∈ (Icc 1 M).filter (fun d => Squarefree d ∧ p ∣ d),rho d)^2 := by
      apply sum_congr rfl
      intro p hp
      exact incidence M p
    _ ≤ ∑ p ∈ P, (S/((p : ℝ)-1))^2 := sum_le_sum hSq
    _ = S^2*(∑ p ∈ P,1/((p : ℝ)-1)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      exact F993CorrectionCertB.divide_square S ((p : ℝ)-1)
    _ ≤ S^2*(8/Rough.Zc x κ) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg S)
      exact F993CorrectionA.offset_tail (Rough.Zc x κ) P hZ
        (fun p hp => (mem_filter.mp hp).2.2)
    _ = _ := F993CorrectionCertB.tail_scale S (Rough.Zc x κ)

theorem main (hPB : CofPlan.PrimeBounds) : PairCorrectionBound := by
  obtain ⟨D,hD,hMean⟩ := F993Mean.mean_bound hPB
  refine ⟨8*D^2,?_⟩
  intro x κ N hx hZ
  let M := ⌊x^(1/5 : ℝ)⌋₊
  have hx0 : 0 < x := by linarith
  have hM1 : 1 ≤ M := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/5)
  have hMx : (M : ℝ) ≤ x := by
    calc
      _ ≤ x^(1/5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one _
  have hLog0 := F993Mean.log_nat_nonneg M
  have hLog : log (M : ℝ) ≤ log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hMx
  have hS0 : 0 ≤ ∑ d ∈ Icc 1 M,rho d := by
    apply sum_nonneg
    intro d hd
    unfold rho
    positivity
  have hSq := pow_le_pow_left₀ hS0 (hMean M) 2
  have hLogSq : (1+log (M : ℝ))^2 ≤ (1+log x)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    _ ≤ 8*(∑ d ∈ Icc 1 M,rho d)^2/Rough.Zc x κ := correction_le x κ N hZ
    _ ≤ 8*(D*(1+log (M : ℝ)))^2/Rough.Zc x κ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num)) (by linarith)
    _ = (8*D^2)*(1+log (M : ℝ))^2/Rough.Zc x κ :=
      F993CorrectionCertB.final_scale D (log (M : ℝ)) (Rough.Zc x κ)
    _ ≤ (8*D^2)*(1+log x)^2/Rough.Zc x κ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLogSq (by positivity)) (by linarith)

end F993CorrectionB

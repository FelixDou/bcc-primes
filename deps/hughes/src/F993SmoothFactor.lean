import F993MeanBound
import F993DivisorMean
import F993ClassErrorTools
noncomputable section
open Classical Finset Real CofTypeI959
namespace F993Smooth

theorem mu_norm (n : ℕ) : ‖(CofPlan.mu n : ℂ)‖ ≤ 1 := by
  simp only [CofPlan.mu, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem H_norm (Z E : ℝ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (m : ℕ) :
    ‖H Z E g m‖ ≤ (m.divisors.card : ℝ) := by
  unfold H
  calc
    _ ≤ ∑ s ∈ m.divisors, ‖if smooth Z s ∧ (s : ℝ) ≤ E ∧ smooth Z (m/s) ∧ (m/s : ℕ) ≤ E then
        g s*(CofPlan.mu (m/s) : ℂ) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ m.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro s hs
      split_ifs
      · rw [norm_mul]
        exact (mul_le_mul (hg s) (mu_norm _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      · simp
    _ = _ := by simp

theorem normalized_H {Z E : ℝ} {g : ℕ → ℂ} {y t : ℕ}
    (hy : 1 ≤ y) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖H Z E g (y*t)‖/(TypeI.tau 4 y : ℝ) ≤ (t.divisors.card : ℝ) := by
  have hA : (0 : ℝ) < TypeI.tau 4 y := by exact_mod_cast F993ClassError.tau_four_pos y hy
  have hY : (y.divisors.card : ℝ) ≤ TypeI.tau 4 y := by
    exact_mod_cast F993ClassError.divisor_le_tau_four y
  apply (div_le_iff₀ hA).mpr
  calc
    _ ≤ ((y*t).divisors.card : ℝ) := H_norm _ _ g hg _
    _ ≤ (y.divisors.card : ℝ)*t.divisors.card := by
      exact_mod_cast F993ClassError.divisor_submul y t
    _ ≤ (TypeI.tau 4 y : ℝ)*t.divisors.card :=
      mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg _)
    _ = (t.divisors.card : ℝ)*TypeI.tau 4 y := mul_comm _ _

theorem term_norm {Z E : ℝ} {g : ℕ → ℂ} {y t : ℕ}
    (hy : 1 ≤ y) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖H Z E g (y*t)/(t.totient : ℂ)/(TypeI.tau 4 y : ℂ)‖ ≤
      (t.divisors.card : ℝ)/(t.totient : ℝ) := by
  rw [norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  have heq : ‖H Z E g (y*t)‖/(t.totient : ℝ)/(TypeI.tau 4 y : ℝ) =
      (‖H Z E g (y*t)‖/(TypeI.tau 4 y : ℝ))/(t.totient : ℝ) := by
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (normalized_H hy hg) (Nat.cast_nonneg _)

theorem smooth_norm_sum (x κ : ℝ) (g : ℕ → ℂ) (B y r N : ℕ)
    (hy : 1 ≤ y) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖smoothFactor x κ g B y r N‖ ≤
      ∑ t ∈ Icc 1 ⌊x^(1/50 : ℝ)⌋₊, (t.divisors.card : ℝ)/(t.totient : ℝ) := by
  unfold smoothFactor
  rw [sum_div]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t ht
  split_ifs
  · exact term_norm hy hg
  · simp
    positivity

theorem main (hPB : CofPlan.PrimeBounds) : SmoothFactorBound := by
  obtain ⟨D,hD,hMean⟩ := F993Mean.mean_bound hPB
  refine ⟨D^2,?_⟩
  intro x κ g B y r N hx hy hg
  let T := ⌊x^(1/50 : ℝ)⌋₊
  have hx0 : 0 < x := by linarith
  have hpow1 : (1 : ℝ) ≤ x^(1/50 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hT1 : 1 ≤ T := by
    dsimp [T]
    apply Nat.le_floor
    simpa using hpow1
  have hTx : (T : ℝ) ≤ x := by
    calc
      _ ≤ x^(1/50 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one _
  have hLog0 := F993Mean.log_nat_nonneg T
  have hLog : log (T : ℝ) ≤ log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < T)) hTx
  have hS0 : 0 ≤ ∑ n ∈ Icc 1 T, F993Mean.rho n := by
    apply sum_nonneg
    intro n hn
    unfold F993Mean.rho
    positivity
  have hSq := pow_le_pow_left₀ hS0 (hMean T) 2
  calc
    _ ≤ ∑ t ∈ Icc 1 T, (t.divisors.card : ℝ)/(t.totient : ℝ) :=
      smooth_norm_sum x κ g B y r N hy hg
    _ ≤ (∑ n ∈ Icc 1 T, F993Mean.rho n)^2 := F993Mean.divisor_phi_sum T
    _ ≤ (D*(1+log (T : ℝ)))^2 := hSq
    _ = D^2*(1+log (T : ℝ))^2 := mul_pow _ _ _
    _ ≤ D^2*(1+log x)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg D)

end F993Smooth

import HeadNonvac605
namespace HeadV613
noncomputable def psiB : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩
noncomputable def etaB : ContDiffBump (5/2 : ℝ) := ⟨1, 3/2, by norm_num, by norm_num⟩
noncomputable def psi : ℝ → ℝ := EngineHead.nonvacHPsi
noncomputable def eta : ℝ → ℝ := etaB
lemma psi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi := psiB.contDiff
lemma psi_compact : HasCompactSupport psi := psiB.hasCompactSupport
lemma psi_bound (x : ℝ) : |psi x| ≤ 1 := by
  change |psiB x| ≤ 1
  rw [abs_of_nonneg psiB.nonneg]
  exact psiB.le_one
lemma psi_zero (x : ℝ) (hx : 5 < |x|) : psi x = 0 := by
  apply psiB.zero_of_le_dist
  simpa [Real.dist_eq, psiB] using hx.le
lemma psi_one (x : ℝ) (hx : |x| ≤ 4) : psi x = 1 := by
  apply psiB.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, psiB] using hx
lemma eta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta := etaB.contDiff
lemma eta_bound (x : ℝ) : |eta x| ≤ 1 := by
  change |etaB x| ≤ 1
  rw [abs_of_nonneg etaB.nonneg]
  exact etaB.le_one
lemma eta_zero (x : ℝ) (hx : x < 1 ∨ 4 < x) : eta x = 0 := by
  apply etaB.zero_of_le_dist
  change (3/2 : ℝ) ≤ |x-5/2|
  rw [le_abs]
  rcases hx with h | h
  · right; linarith
  · left; linarith
lemma eta_pos (x : ℝ) (h1 : 1 < x) (h4 : x < 4) : 0 < eta x := by
  apply etaB.pos_of_mem_ball
  change |x-5/2| < (3/2 : ℝ)
  rw [abs_lt]
  constructor <;> linarith
lemma fixed_arithmetic :
    (1 : ℤ) ≠ 0 ∧ (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1/10 ∧ (0 : ℝ) < 3/10 ∧
    (2 : ℝ)*(3/10)+3*(1/10)<1 ∧ (0 : ℝ)<1/20 ∧ (1/20 : ℝ)+1<2 ∧
    (2 : ℝ)*(1/20)+2≤(1/10)*21 ∧ (20 : ℝ)*(21+3*2+1/20+2)≤600 ∧
    (0 : ℝ)<1 ∧ (1/10 : ℝ)<3/10 := by norm_num
end HeadV613

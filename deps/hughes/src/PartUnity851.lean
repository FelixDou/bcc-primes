import EngAsmDefs

namespace PartUnity851

noncomputable def phi (t : ℝ) : ℝ := Real.smoothTransition (t - 1)
noncomputable def eta (t : ℝ) : ℝ := phi t - phi (t / 2)
noncomputable def psi : ℝ → ℝ :=
  (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

theorem phi_low {t : ℝ} (ht : t ≤ 1) : phi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem phi_high {t : ℝ} (ht : 2 ≤ t) : phi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem eta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) phi :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hp.sub (hp.comp (contDiff_id.div_const 2))

theorem eta_support (t : ℝ) (ht : t < 1 ∨ 4 < t) : eta t = 0 := by
  rcases ht with ht | ht
  · rw [eta, phi_low ht.le, phi_low (by linarith)]
    simp
  · rw [eta, phi_high (by linarith), phi_high (by linarith)]
    simp

theorem eta_bound (t : ℝ) : |eta t| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (t-1)
  have h2 := Real.smoothTransition.le_one (t-1)
  have h3 := Real.smoothTransition.nonneg (t/2-1)
  have h4 := Real.smoothTransition.le_one (t/2-1)
  rw [eta, phi, phi, abs_le]
  constructor <;> linarith

theorem telescope (n : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range n, eta (t / (2 : ℝ)^j) = phi t - phi (t/(2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, eta, pow_succ]
    have h : t / (2:ℝ)^n / 2 = t / ((2:ℝ)^n * 2) := by ring
    rw [h]
    ring

theorem partition (n : ℕ) (t : ℝ) (ht : 2 ≤ t) (htn : t ≤ (2:ℝ)^n) :
    ∑ j ∈ Finset.range n, eta (t / (2 : ℝ)^j) = 1 := by
  rw [telescope, phi_high ht, phi_low ((div_le_one (by positivity)).2 htn)]
  norm_num

theorem psi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi := ContDiffBump.contDiff _
theorem psi_compact : HasCompactSupport psi := ContDiffBump.hasCompactSupport _
theorem psi_one (t : ℝ) (ht : |t| ≤ 4) : psi t = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq] using ht
theorem psi_bound (t : ℝ) : |psi t| ≤ 1 := by
  unfold psi
  rw [abs_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _
theorem psi_support (t : ℝ) (ht : (5:ℝ) < |t|) : psi t = 0 := by
  apply ContDiffBump.zero_of_le_dist
  simpa [Real.dist_eq] using ht.le

theorem partUnity : ∃ eta0 psi0 : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) eta0 ∧
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → eta0 t = 0) ∧
    (∀ t : ℝ, |eta0 t| ≤ 1) ∧
    (∀ n : ℕ, ∀ t : ℝ, 2 ≤ t → t ≤ (2:ℝ)^n →
      ∑ j ∈ Finset.range n, eta0 (t / (2:ℝ)^j) = 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) psi0 ∧ HasCompactSupport psi0 ∧
    (∀ t : ℝ, |psi0 t| ≤ 1) ∧
    (∀ t : ℝ, 5 < |t| → psi0 t = 0) ∧
    (∀ t : ℝ, |t| ≤ 4 → psi0 t = 1) :=
  ⟨eta, psi, eta_smooth, eta_support, eta_bound, partition,
    psi_smooth, psi_compact, psi_bound, psi_support, psi_one⟩

end PartUnity851

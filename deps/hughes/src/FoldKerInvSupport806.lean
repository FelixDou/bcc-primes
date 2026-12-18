import FoldKerInvCoordinates806

open MeasureTheory Complex Real FourierTransform Set

namespace FoldKer792806

theorem log_sub_le_twice {a b : ℝ} (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ 2 * (b - a) := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hlog : 0 ≤ Real.log b - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log hap hab)
  have h := Real.log_le_sub_one_of_pos (div_pos hbp hap)
  rw [Real.log_div hbp.ne' hap.ne'] at h
  have hh : a * (Real.log b - Real.log a) ≤ b - a := by
    calc
      _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h hap.le
      _ = b - a := by field_simp
  nlinarith

theorem abs_log_sub_le_twice {a b : ℝ} (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b) :
    |Real.log b - Real.log a| ≤ 2 * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact log_sub_le_twice ha hb hab
  · rw [abs_sub_comm (Real.log b), abs_sub_comm b]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact log_sub_le_twice hb ha hba

theorem kernel_continuous (φ ψ : ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (X lam : ℝ) : Continuous (Function.uncurry (kernel φ ψ X lam)) := by
  unfold kernel Function.uncurry
  fun_prop

theorem kernel_smooth (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (X lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (kernel φ ψ X lam)) := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      φ (Real.exp p.1) * φ (Real.exp (p.1 + p.2 / X))) := by fun_prop
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      X * Real.exp p.1 * (Real.exp (p.2 / X) - 1)) := by fun_prop
  have haC := Complex.ofRealCLM.contDiff.comp ha
  have hψC := Complex.ofRealCLM.contDiff.comp (hψ.comp hu)
  have huC := Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := lam)).mul hu)
  exact (haC.mul hψC).mul (((contDiff_const (c := (2 * π * I : ℂ))).mul huC).cexp)

/-- Uniform support in z and q uses only pointwise cutoff vanishing. -/
theorem kernel_support_bound (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam z q : ℝ} (hX : 0 < X)
    (hψ : ∀ u : ℝ, R < |u| → ψ u = 0)
    (hk : kernel φ ψ X lam z q ≠ 0) :
    Real.log (1 / 2) ≤ z ∧ z ≤ Real.log 32 ∧ |q| ≤ 2 * R := by
  let a := Real.exp z
  let b := Real.exp (z + q / X)
  let u := X * Real.exp z * (Real.exp (q / X) - 1)
  have hφa : φ a ≠ 0 := by
    intro h
    apply hk
    simp [kernel, a] at h ⊢
    rw [h]
    simp
  have hφb : φ b ≠ 0 := by
    intro h
    apply hk
    simp only [kernel]
    simp only [b] at h
    rw [h]
    simp
  have hψu : ψ u ≠ 0 := by
    intro h
    apply hk
    simp only [kernel]
    simp only [u] at h
    rw [h]
    simp
  have hal : (1 / 2 : ℝ) ≤ a := le_of_not_gt (fun h => hφa (hφ a (Or.inl h)))
  have hau : a ≤ 32 := le_of_not_gt (fun h => hφa (hφ a (Or.inr h)))
  have hbl : (1 / 2 : ℝ) ≤ b := le_of_not_gt (fun h => hφb (hφ b (Or.inl h)))
  have hur : |u| ≤ R := le_of_not_gt (fun h => hψu (hψ u h))
  have hla : Real.log a = z := Real.log_exp z
  have hlb : Real.log b = z + q / X := Real.log_exp _
  have hu : u = X * (b - a) := by dsimp [u, b, a]; rw [Real.exp_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hla]
    exact Real.log_le_log (by norm_num) hal
  · rw [← hla]
    exact Real.log_le_log (Real.exp_pos z) hau
  · have hlog := abs_log_sub_le_twice hal hbl
    rw [hla, hlb] at hlog
    have hsub : z + q / X - z = q / X := by ring
    rw [hsub, abs_div, abs_of_pos hX] at hlog
    have hq : |q| ≤ 2 * |u| := by
      rw [hu, abs_mul, abs_of_pos hX]
      have ht := (div_le_iff₀ hX).mp hlog
      nlinarith
    linarith

theorem kernel_hasCompactSupport (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) :
    HasCompactSupport (Function.uncurry (kernel φ ψ X lam)) := by
  apply HasCompactSupport.intro (isCompact_Icc.prod (isCompact_Icc :
    IsCompact (Set.Icc (-2 * R) (2 * R))))
  intro p hp
  by_contra hn
  obtain ⟨hzl, hzu, hq⟩ := kernel_support_bound φ ψ hφ hX hψ hn
  apply hp
  refine ⟨⟨hzl, hzu⟩, ?_⟩
  simpa only [neg_mul, Set.mem_Icc] using abs_le.mp hq

theorem compact_support_radius {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, R < |u| → ψ u = 0 := by
  obtain ⟨R, hR, hb⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, hR, ?_⟩
  intro u hu
  by_contra h
  have := hb u (subset_tsupport ψ h)
  rw [Real.norm_eq_abs] at this
  linarith

theorem kernel_zslice_compact (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) (q : ℝ) :
    HasCompactSupport (fun z => kernel φ ψ X lam z q) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (Real.log (1 / 2)) (Real.log 32)))
  intro z hz
  by_contra hn
  obtain ⟨hzl, hzu, _⟩ := kernel_support_bound φ ψ hφ hX hψ hn
  exact hz ⟨hzl, hzu⟩

theorem kernel_qslice_compact (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) (z : ℝ) :
    HasCompactSupport (fun q => kernel φ ψ X lam z q) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-(2 * R)) (2 * R)))
  intro q hq
  by_contra hn
  have hb := (kernel_support_bound φ ψ hφ hX hψ hn).2.2
  exact hq (abs_le.mp hb)

theorem kernel_zslice_fourier_integrable (φ ψ : ℝ → ℝ)
    (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) (q : ℝ) :
    Integrable (𝓕 (fun z => kernel φ ψ X lam z q)) := by
  have hs := (kernel_smooth φ ψ hφs hψs X lam).comp
    (contDiff_id.prodMk (contDiff_const (c := q)))
  exact integrable_fourier_C2 (hs.of_le (by simp))
    (kernel_zslice_compact φ ψ hφ hX hψ q)

noncomputable def cutoffBump : ContDiffBump (17 / 2 : ℝ) :=
  ⟨15 / 2, 8, by norm_num, by norm_num⟩

theorem cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) (cutoffBump : ℝ → ℝ) :=
  cutoffBump.contDiff

theorem cutoff_compact : HasCompactSupport (cutoffBump : ℝ → ℝ) :=
  cutoffBump.hasCompactSupport

theorem cutoff_one (w : ℝ) (hw : 1 ≤ w) (hw' : w ≤ 16) : cutoffBump w = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  change |w - 17 / 2| ≤ 15 / 2
  rw [abs_le]
  constructor <;> linarith

theorem cutoff_zero (y : ℝ) (hy : y < (1 / 2 : ℝ) ∨ 32 < y) : cutoffBump y = 0 := by
  apply cutoffBump.zero_of_le_dist
  change 8 ≤ |y - 17 / 2|
  rcases hy with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith


end FoldKer792806

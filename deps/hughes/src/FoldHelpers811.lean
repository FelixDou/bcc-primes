import ArcsFoldPlan
-- unit: ArcIntHelpers795.lean (sha256 54aed0fa0fe33a32...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. Shared helper lemmas (no intermediate of the Plan is proved here): sig, phases, aval,
the tuple sum, AM-GM, interval monotonicity and reflection, if-to-interval integrals, continuity of Bl, dpoly, Qp,
the unimodular phase, and |F| <= CF from the decay bound. Used by BlSup795, MainCore795, ArcIntMain795, TailInterval795.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

theorem norm_sig_le (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1) (n : ℕ) : ‖sig ρ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hρ p)

theorem norm_exp_phase (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_natCast_cpow_tI (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖((n : ℂ)) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem aval_pos (X : Data) (b : Tup X) : 0 < aval b := by
  unfold aval
  apply Finset.prod_pos
  intro i _
  have h := (b i).2
  simp only [ArcsFold.Dirty.P, Finset.mem_filter] at h
  exact h.2.pos

theorem sum_inv_aval (X : Data) :
    (∑ b : Tup X, (1 : ℝ) / (aval b : ℝ)) = ∏ i : Fin X.K, Vb X i := by
  have h1 : ∀ b : Tup X, (1 : ℝ) / (aval b : ℝ) = ∏ i, (1 : ℝ) / ((b i).1 : ℝ) := by
    intro b
    unfold aval
    rw [Nat.cast_prod]
    simp only [one_div]
    rw [Finset.prod_inv_distrib]
  simp_rw [h1]
  unfold Vb
  have h2 : ∀ i : Fin X.K, (∑ p ∈ P X i, (1 : ℝ) / (p : ℝ)) =
      ∑ p : {p // p ∈ P X i}, (1 : ℝ) / ((p : ℕ) : ℝ) :=
    fun i => (Finset.sum_coe_sort (P X i) (fun p : ℕ => (1 : ℝ) / (p : ℝ))).symm
  rw [Finset.prod_congr rfl (fun i _ => h2 i)]
  rw [Fintype.prod_sum (fun i (p : {p // p ∈ P X i}) => (1 : ℝ) / ((p : ℕ) : ℝ))]

theorem amgm (lam x y : ℝ) (hl : 0 < lam) : x * y ≤ (lam * x ^ 2 + lam⁻¹ * y ^ 2) / 2 := by
  have key : lam * x ^ 2 + lam⁻¹ * y ^ 2 - 2 * (x * y) = lam⁻¹ * (lam * x - y) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ lam⁻¹ * (lam * x - y) ^ 2 := by positivity
  linarith

/-- `∫_{-T}^{T} |g(s-t)|^2 dt ≤ ∫_{-T'}^{T'} |g|^2` when `|s| + T ≤ T'`. -/
theorem shift_bound (g : ℝ → ℂ) (hg : Continuous g) (s T T' : ℝ) (hT : 0 ≤ T)
    (hs : |s| + T ≤ T') :
    (∫ t in (-T)..T, ‖g (s - t)‖ ^ 2) ≤ ∫ t in (-T')..T', ‖g t‖ ^ 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => ‖g u‖ ^ 2) s]
  have h1 := neg_abs_le s
  have h2 := le_abs_self s
  apply intervalIntegral.integral_mono_interval
  · linarith
  · linarith
  · linarith
  · exact Filter.Eventually.of_forall (fun u => by positivity)
  · exact (by fun_prop : Continuous (fun u => ‖g u‖ ^ 2)).intervalIntegrable _ _

theorem mono_bound (f : ℝ → ℂ) (hf : Continuous f) (T T' : ℝ) (hT : 0 ≤ T) (hTT : T ≤ T') :
    (∫ t in (-T)..T, ‖f t‖ ^ 2) ≤ ∫ t in (-T')..T', ‖f t‖ ^ 2 := by
  apply intervalIntegral.integral_mono_interval
  · linarith
  · linarith
  · linarith
  · exact Filter.Eventually.of_forall (fun u => by positivity)
  · exact (by fun_prop : Continuous (fun u => ‖f u‖ ^ 2)).intervalIntegrable _ _

/-- An `if` on `|t| ≤ T` integrates as the interval integral. -/
theorem integral_ite_abs (φ : ℝ → ℝ) (hφ : Continuous φ) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t : ℝ, if |t| ≤ T then φ t else 0) = ∫ t in (-T)..T, φ t := by
  have hset : {t : ℝ | |t| ≤ T} = Set.Icc (-T) T := by
    ext t; simp [abs_le]
  have heq : (fun t : ℝ => if |t| ≤ T then φ t else 0) = Set.indicator (Set.Icc (-T) T) φ := by
    funext t
    simp only [Set.indicator, Set.mem_Icc, abs_le]
  rw [heq, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

theorem integrable_ite_abs (φ : ℝ → ℝ) (hφ : Continuous φ) (T : ℝ) :
    Integrable (fun t : ℝ => if |t| ≤ T then φ t else 0) := by
  have heq : (fun t : ℝ => if |t| ≤ T then φ t else 0) = Set.indicator (Set.Icc (-T) T) φ := by
    funext t
    simp only [Set.indicator, Set.mem_Icc, abs_le]
  rw [heq]
  exact (hφ.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

theorem cont_cpow_nat (n : ℕ) (hn : 0 < n) :
    Continuous (fun t : ℝ => ((n : ℕ) : ℂ) ^ ((t : ℂ) * I)) :=
  (continuous_ofReal.mul continuous_const).const_cpow (Or.inl (by exact_mod_cast hn.ne'))

theorem cont_dpoly (N : ℕ) (a : ℕ → ℂ) : Continuous (ArcsFold.ArcsMV.dpoly N a) := by
  unfold ArcsFold.ArcsMV.dpoly
  apply continuous_finset_sum
  intro n hn
  have h1 := (Finset.mem_Icc.mp hn).1
  exact continuous_const.mul (cont_cpow_nat n (by omega))

theorem cont_Bl (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) :
    Continuous (Bl X Y η μ ρ) := by
  unfold Bl
  apply continuous_const.mul
  apply continuous_finset_sum
  intro b _
  exact continuous_const.mul (cont_cpow_nat _ (aval_pos X b))

theorem cont_Qp (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) :
    Continuous (Qp X Y η μ ρ M N q s0 χm χk α β) := by
  have h1 := cont_Bl X Y η μ ρ
  have h2 : Continuous (Mal M q s0 χm α) := by
    unfold Mal
    exact continuous_const.mul (cont_dpoly _ _)
  have h3 : Continuous (Nbe N q χk β) := by
    unfold Nbe
    exact continuous_const.mul (cont_dpoly _ _)
  exact (h1.mul h2).mul h3

theorem norm_phase (Z : ℝ) (hZ : 0 < Z) (s : ℝ) : ‖((Z : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
  simp

theorem cont_phase (Z : ℝ) (hZ : 0 < Z) :
    Continuous (fun s : ℝ => ((Z : ℝ) : ℂ) ^ (-((s : ℂ) * I))) :=
  (continuous_ofReal.mul continuous_const).neg.const_cpow (Or.inl (by exact_mod_cast hZ.ne'))

theorem F_le (F : ℝ → ℝ → ℂ) (CF D : ℝ) (j : ℕ) (hD : 0 < D)
    (hFb : ∀ v s : ℝ, ‖F v s‖ ≤
      CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ))) :
    0 ≤ CF ∧ ∀ v s, ‖F v s‖ ≤ CF := by
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  refine ⟨hCF, fun v s => ?_⟩
  have hv1 : 1 ≤ 1 + |v| / D := by
    have := div_nonneg (abs_nonneg v) hD.le
    linarith
  have hs1 : 1 ≤ 1 + |s| / D := by
    have := div_nonneg (abs_nonneg s) hD.le
    linarith
  have hj : -(j : ℝ) ≤ 0 := by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have h1 : (1 + |v| / D) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv1 hj
  have h2 : (1 + |s| / D) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 hj
  have h2' : 0 ≤ (1 + |s| / D) ^ (-(j : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc ‖F v s‖ ≤ CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ)) := hFb v s
    _ ≤ CF * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCF) h2 h2' (by linarith)
    _ = CF := by ring

end ArcIntFold811

import FoldHelpers811
-- unit: TailInterval795.lean (sha256 001b196d4979b65a...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. First pieces of `ArcsFold.ArcsMJ.ArcIntTail` (the paper line 1066), n41 section 6. `BlSup` enters as a
hypothesis, as in ArcIntTail itself: (T1) `adm_support_bound`; (T2) `qp_sq_le`, `qp_int_le`; (T3) `interval_bound`.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory


theorem norm_moebius_le (r : ℕ) : ‖((ArithmeticFunction.moebius r : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem adm_support_bound (x κ M : ℝ) (α : ℤ → ℂ) (hM : 0 ≤ M) (h : Adm x κ M α) :
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧ (∀ m : ℤ, ‖α m‖ ≤ 1) := by
  obtain ⟨v, M1, M2, g0, _hv, hM1, _hM12, hM2, hg0, hα⟩ := h
  constructor
  · intro m hm
    rw [hα m] at hm
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨lt_of_le_of_lt hM1 hc.1, le_trans hc.2 hM2⟩
    · rw [if_neg hc] at hm
      exact absurd rfl hm
  · intro m
    rw [hα m]
    split_ifs with hc hc2
    · have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt hM (lt_of_le_of_lt hM1 hc.1)
      rw [norm_mul, norm_mul, norm_mul, norm_one, mul_one]
      have e1 : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [← Complex.ofReal_intCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
        simp
      rw [e1, one_mul]
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hg0 _) (norm_moebius_le _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [norm_mul, norm_mul, norm_mul, norm_zero, mul_zero]
      exact zero_le_one
    · rw [norm_zero]
      exact zero_le_one

theorem qp_sq_le (hBl : ArcsFold.ArcsMJ.BlSup) (X : Data) (Y : ℝ) (hY : 0 < Y) (η0 : ℝ → ℝ) (hη : Continuous η0)
    (hsupp : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) (μ : ℝ) (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1)
    (M N : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2 ≤
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
        ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 := by
  have hB := hBl η0 hη hsupp X Y μ ρ hY hρ t
  have e : Qp X Y η0 μ ρ M N q s0 χm χk α β t =
      Bl X Y η0 μ ρ t * (Mal M q s0 χm α t * Nbe N q χk β t) := by
    unfold Qp
    ring
  rw [e, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr

theorem qp_int_le (hBl : ArcsFold.ArcsMJ.BlSup) (X : Data) (Y : ℝ) (hY : 0 < Y) (η0 : ℝ → ℝ) (hη : Continuous η0)
    (hsupp : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) (μ : ℝ) (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1)
    (M N : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (T0 T Bmv : ℝ)
    (hT : 0 ≤ T)
    (hMv : (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤ Bmv) :
    (∫ t in T0..(T0 + T), ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) ≤
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * Bmv := by
  have hc1 : Continuous (fun t => ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) :=
    (cont_Qp X Y η0 μ ρ M N q s0 χm χk α β).norm.pow 2
  have hMal : Continuous (Mal M q s0 χm α) := by
    unfold Mal
    exact continuous_const.mul (cont_dpoly _ _)
  have hNbe : Continuous (Nbe N q χk β) := by
    unfold Nbe
    exact continuous_const.mul (cont_dpoly _ _)
  have hc2 : Continuous (fun t => (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
      ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) :=
    continuous_const.mul ((hMal.mul hNbe).norm.pow 2)
  calc (∫ t in T0..(T0 + T), ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2)
      ≤ ∫ t in T0..(T0 + T), (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _)
          (fun t _ => qp_sq_le hBl X Y hY η0 hη hsupp μ ρ hρ M N q s0 χm χk α β t)
    _ = (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          ∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * Bmv :=
        mul_le_mul_of_nonneg_left hMv (by positivity)

/-- The interval bound (I) of n41 section 6, uniform in the shift `s`. -/
theorem interval_bound (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (c H s1 s2 : ℝ)
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hfI : ∀ T0 T : ℝ, 0 ≤ T → (∫ t in T0..(T0 + T), ‖f t‖ ^ 2) ≤ c / s1 * (1 + T / H))
    (hgI : ∀ T0 T : ℝ, 0 ≤ T → (∫ t in T0..(T0 + T), ‖g t‖ ^ 2) ≤ c / s2 * (1 + T / H))
    (s a l : ℝ) (hl : 0 ≤ l) :
    (∫ t in a..(a + l), ‖f t‖ * ‖g (s - t)‖) ≤ c / Real.sqrt (s1 * s2) * (1 + l / H) := by
  set lam : ℝ := Real.sqrt s1 / Real.sqrt s2 with hlam
  have hq1 : 0 < Real.sqrt s1 := Real.sqrt_pos.2 hs1
  have hq2 : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2
  have hl0 : 0 < lam := div_pos hq1 hq2
  have i1 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) MeasureTheory.volume a (a + l) :=
    (by fun_prop : Continuous (fun t => ‖f t‖ ^ 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖g (s - t)‖ ^ 2) MeasureTheory.volume a (a + l) :=
    (by fun_prop : Continuous (fun t => ‖g (s - t)‖ ^ 2)).intervalIntegrable _ _
  have hshift : (∫ t in a..(a + l), ‖g (s - t)‖ ^ 2) =
      ∫ t in (s - a - l)..((s - a - l) + l), ‖g t‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => ‖g u‖ ^ 2) s]
    congr 1 <;> ring
  have hH1 : 0 ≤ 1 + l / H := by
    have := div_nonneg hl hH.le
    linarith
  calc (∫ t in a..(a + l), ‖f t‖ * ‖g (s - t)‖)
      ≤ ∫ t in a..(a + l), (lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2 := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · exact (by fun_prop : Continuous (fun t => ‖f t‖ * ‖g (s - t)‖)).intervalIntegrable _ _
        · exact (by fun_prop : Continuous (fun t =>
            (lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2)).intervalIntegrable _ _
        · intro t _
          exact amgm lam ‖f t‖ ‖g (s - t)‖ hl0
    _ = (lam * (∫ t in a..(a + l), ‖f t‖ ^ 2) +
          lam⁻¹ * ∫ t in a..(a + l), ‖g (s - t)‖ ^ 2) / 2 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (i1.const_mul lam) (i2.const_mul lam⁻¹),
          intervalIntegral.integral_div]
    _ ≤ (lam * (c / s1 * (1 + l / H)) + lam⁻¹ * (c / s2 * (1 + l / H))) / 2 := by
        rw [hshift]
        have e1 := hfI a l hl
        have e2 := hgI (s - a - l) l hl
        have hli : 0 < lam⁻¹ := inv_pos.2 hl0
        have : lam * (∫ t in a..(a + l), ‖f t‖ ^ 2) +
            lam⁻¹ * (∫ t in (s - a - l)..((s - a - l) + l), ‖g t‖ ^ 2) ≤
            lam * (c / s1 * (1 + l / H)) + lam⁻¹ * (c / s2 * (1 + l / H)) := by
          nlinarith
        linarith
    _ = c / Real.sqrt (s1 * s2) * (1 + l / H) := by
        rw [hlam, Real.sqrt_mul hs1.le]
        field_simp
        simp only [Real.sq_sqrt hs1.le, Real.sq_sqrt hs2.le]
        ring

end ArcIntFold811

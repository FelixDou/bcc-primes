import ArcsFoldPlan

/-!
unit. `ArcsFold.ArcsMJ.BlSup` (the paper line 1066, (U4)): `‖Bl X Y η0 μ ρ t‖ ≤ 4 sup |η0|`.
If `η0 (n/Y) ≠ 0` then `n/Y ≤ 4`, so `Y⁻¹ ≤ 4/n`; `|sig ρ n| ≤ 1`, the phases have modulus 1,
and `∑_{b ∈ Tup X} 1/aval b = ∏_i V_i`. If `∏ V_i = 0` then `Bl = 0`.
-/

namespace FoldSup810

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

theorem blSup : ArcsFold.ArcsMJ.BlSup := by
  intro η0 hη0 hsupp X Y μ ρ hY hρ t
  set S := sSup (Set.range (fun y : ℝ => |η0 y|)) with hS
  have hcs : HasCompactSupport (fun y : ℝ => |η0 y|) := by
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 4))
    intro y hy
    simp only [Set.mem_Icc, not_and_or, not_le] at hy
    simp [hsupp y hy]
  have hbdd : BddAbove (Set.range (fun y : ℝ => |η0 y|)) :=
    (continuous_abs.comp hη0).bddAbove_range_of_hasCompactSupport hcs
  have hle : ∀ y, |η0 y| ≤ S := fun y => le_csSup hbdd ⟨y, rfl⟩
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hle 0)
  have hV0 : 0 ≤ ∏ i : Fin X.K, Vb X i :=
    Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun p _ => by positivity))
  set T : Tup X → ℂ := fun b => sig ρ (aval b) * ((η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ)) *
      ((aval b : ℕ) : ℂ) ^ ((t : ℂ) * I) with hT
  have hterm : ∀ b : Tup X, Y⁻¹ * ‖T b‖ ≤ 4 * S * ((1 : ℝ) / (aval b : ℝ)) := by
    intro b
    have hn := aval_pos X b
    have hnR : (0 : ℝ) < (aval b : ℝ) := by exact_mod_cast hn
    simp only [hT]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_phase, norm_natCast_cpow_tI _ hn,
      Complex.norm_real, Real.norm_eq_abs]
    have hsig := norm_sig_le ρ hρ (aval b)
    have hsig0 := norm_nonneg (sig ρ (aval b))
    by_cases hz : η0 ((aval b : ℝ) / Y) = 0
    · rw [hz]
      simp only [abs_zero, mul_zero, mul_one]
      positivity
    · have h4 : (aval b : ℝ) / Y ≤ 4 := by
        by_contra hcon
        exact hz (hsupp _ (Or.inr (lt_of_not_ge hcon)))
      have h4' : (aval b : ℝ) ≤ 4 * Y := by
        rw [div_le_iff₀ hY] at h4
        exact h4
      have hYn : Y⁻¹ ≤ 4 / (aval b : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hY hnR]
        linarith
      have habs := hle ((aval b : ℝ) / Y)
      have habs0 := abs_nonneg (η0 ((aval b : ℝ) / Y))
      calc Y⁻¹ * (‖sig ρ (aval b)‖ * |η0 ((aval b : ℝ) / Y)| * 1 * 1)
          ≤ (4 / (aval b : ℝ)) * (1 * S) := by
            apply mul_le_mul hYn _ (by positivity) (by positivity)
            nlinarith
        _ = 4 * S * ((1 : ℝ) / (aval b : ℝ)) := by ring
  have hsum : Y⁻¹ * ‖∑ b : Tup X, T b‖ ≤ 4 * S * ∏ i : Fin X.K, Vb X i := by
    calc Y⁻¹ * ‖∑ b : Tup X, T b‖ ≤ Y⁻¹ * ∑ b : Tup X, ‖T b‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hY.le)
      _ = ∑ b : Tup X, Y⁻¹ * ‖T b‖ := by rw [Finset.mul_sum]
      _ ≤ ∑ b : Tup X, 4 * S * ((1 : ℝ) / (aval b : ℝ)) := Finset.sum_le_sum (fun b _ => hterm b)
      _ = 4 * S * ∑ b : Tup X, (1 : ℝ) / (aval b : ℝ) := by rw [Finset.mul_sum]
      _ = 4 * S * ∏ i : Fin X.K, Vb X i := by rw [sum_inv_aval]
  have hBl : Bl X Y η0 μ ρ t = ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
      ∑ b : Tup X, T b := rfl
  rw [hBl, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hV0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, mul_assoc]
  rcases eq_or_lt_of_le hV0 with h0 | hpos
  · rw [← h0]
    simp only [inv_zero, zero_mul]
    positivity
  · calc (∏ i : Fin X.K, Vb X i)⁻¹ * (Y⁻¹ * ‖∑ b : Tup X, T b‖)
        ≤ (∏ i : Fin X.K, Vb X i)⁻¹ * (4 * S * ∏ i : Fin X.K, Vb X i) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hV0)
      _ = 4 * S := by field_simp

end FoldSup810

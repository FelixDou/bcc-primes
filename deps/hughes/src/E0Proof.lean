import CleanPieces
import CleanC1
import CleanC2

/-!
unit: `CleanC1.C1 → CleanC2.C2 → Clean.CmpIdent → Clean.E0Bound`.
Local check only (not the stage gate).
-/

open MeasureTheory Reg Matrix

namespace E0P

theorem isBound_reindex {α β : Type} [Fintype α] [Fintype β] (σ : α ≃ β)
    (N : Matrix β β ℂ) (c : ℝ) (h : IsBound N c) :
    IsBound (fun i j => N (σ i) (σ j) : Matrix α α ℂ) c := by
  refine ⟨h.1, fun x => ?_⟩
  have key : ∀ i, ((fun i j => N (σ i) (σ j) : Matrix α α ℂ) *ᵥ x) i
      = (N *ᵥ (x ∘ σ.symm)) (σ i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Function.comp]
    exact Fintype.sum_equiv σ _ _ (fun j => by simp)
  have h1 : normSq ((fun i j => N (σ i) (σ j) : Matrix α α ℂ) *ᵥ x) = normSq (N *ᵥ (x ∘ σ.symm)) := by
    unfold normSq
    exact Fintype.sum_equiv σ _ _ (fun i => by rw [key i])
  have h2 : normSq (x ∘ σ.symm) = normSq x := by
    unfold normSq
    exact Fintype.sum_equiv σ.symm _ _ (fun j => by simp)
  rw [h1, ← h2]
  exact h.2 _

theorem isBound_smul {m n : Type} [Fintype m] [Fintype n] (r : ℝ) (hr : 0 ≤ r)
    (N : Matrix m n ℂ) (c : ℝ) (h : IsBound N c) :
    IsBound (fun i j => (r : ℂ) * N i j : Matrix m n ℂ) (r * c) := by
  refine ⟨mul_nonneg hr h.1, fun x => ?_⟩
  have key : ∀ i, ((fun i j => (r : ℂ) * N i j : Matrix m n ℂ) *ᵥ x) i = (r : ℂ) * (N *ᵥ x) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have h1 : normSq ((fun i j => (r : ℂ) * N i j : Matrix m n ℂ) *ᵥ x) = r ^ 2 * normSq (N *ᵥ x) := by
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [key i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1]
  have := h.2 x
  calc r ^ 2 * normSq (N *ᵥ x) ≤ r ^ 2 * (c ^ 2 * normSq x) :=
        mul_le_mul_of_nonneg_left this (sq_nonneg r)
    _ = (r * c) ^ 2 * normSq x := by ring

theorem isBound_mono {m n : Type} [Fintype m] [Fintype n] (N : Matrix m n ℂ) (c c' : ℝ)
    (h : IsBound N c) (hc : c ≤ c') : IsBound N c' := by
  refine ⟨le_trans h.1 hc, fun x => ?_⟩
  have hx : 0 ≤ normSq x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsq : c ^ 2 ≤ c' ^ 2 := pow_le_pow_left₀ h.1 hc 2
  exact le_trans (h.2 x) (mul_le_mul_of_nonneg_right hsq hx)

/-- κ ↦ (κ.1, κ.2). -/
def sig1 (A A' : ℝ) : Clean.boxR A A' ≃ CleanC1.R A A' where
  toFun κ := (⟨κ.1.1, (Finset.mem_product.1 κ.2).1⟩, ⟨κ.1.2, (Finset.mem_product.1 κ.2).2⟩)
  invFun u := ⟨(u.1.1, u.2.1), Finset.mem_product.2 ⟨u.1.2, u.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- κ ↦ (κ.2, κ.1): the box with sides swapped. -/
def sig2 (A A' : ℝ) : Clean.boxR A A' ≃ CleanC1.R A' A where
  toFun κ := (⟨κ.1.2, (Finset.mem_product.1 κ.2).2⟩, ⟨κ.1.1, (Finset.mem_product.1 κ.2).1⟩)
  invFun u := ⟨(u.2.1, u.1.1), Finset.mem_product.2 ⟨u.2.2, u.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem measurable_dZ : Measurable Dirty.dZ := by
  unfold Dirty.dZ
  have : (fun x : ℝ => |x - (round x : ℝ)|) = fun x : ℝ => |x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by
    funext x; rw [round_eq]
  rw [this]
  have hf : Measurable (fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.add_const _))
  exact (measurable_id.sub hf).abs

theorem measurableSet_M1 (L A0 Y : ℝ) : MeasurableSet (Dirty.M1 L A0 Y) := by
  have hset : Dirty.M1 L A0 Y = ({θ : ℝ | 0 ≤ θ} ∩ {θ | θ < 1}) ∩
      ⋃ kk : ℕ, ⋃ h : ℤ, ({_θ : ℝ | 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1} ∩
        {θ : ℝ | Dirty.dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}) := by
    ext θ
    simp only [Dirty.M1, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, and_assoc]
  rw [hset]
  refine (measurableSet_le measurable_const measurable_id |>.inter
    (measurableSet_lt measurable_id measurable_const)).inter ?_
  refine MeasurableSet.iUnion (fun kk => MeasurableSet.iUnion (fun h => ?_))
  exact (MeasurableSet.const _).inter
    (measurableSet_le (measurable_dZ.comp (measurable_id.sub_const _)) measurable_const)

theorem main (hC1 : CleanC1.C1) (hC2 : CleanC2.C2) (hId : Clean.CmpIdent) : Clean.E0Bound := by
  intro hNB k L A0 G0 G1 Cbox A A' g ε W hcmp hL hA0 hY hψ hA hA' hAA hA8 hA'8 hε
  -- data
  let S : Set ℝ := Set.Ico (0 : ℝ) 1 \ Dirty.M1 L A0 k.Y
  let F : ℝ → Matrix (Clean.boxR A A') (Clean.boxR A A') ℂ := fun θ κ l =>
    ((k.Y⁻¹ * k.ψ1 (((ε * Count.det κ.1 l.1 : ℤ) : ℝ) / k.Y) : ℝ) : ℂ) *
      CleanC2.e (θ * ((ε * Count.det κ.1 l.1 : ℤ) : ℝ))
  -- Step 4: E0 = E W S F
  have hE : Clean.E0 k A A' ε W = CleanC2.E W S F := by
    funext x y
    simp only [Clean.E0, CleanC2.E, CleanC2.phase, CleanC2.e, F]
    rw [hcmp, hId L A0 k.Y (ε * Count.det x.1.1 y.1.1 - x.2.1 + y.2.1), ← integral_const_mul]
    refine setIntegral_congr_fun (by
      exact (measurableSet_Ico.diff (measurableSet_M1 L A0 k.Y))) (fun θ _ => ?_)
    rw [show ∀ c a b : ℂ, c * Complex.exp a * Complex.exp b = c * Complex.exp (a + b) from
      fun c a b => by rw [mul_assoc, ← Complex.exp_add]]
    congr 2
    push_cast
    ring
  -- Step 1: signs
  have hYpos : 0 < k.Y := lt_of_lt_of_le one_pos hY
  have hCpos : 0 < Cbox := by
    by_contra hc
    push_neg at hc
    have h1 : 1 ≤ A * A' := one_le_mul_of_one_le_of_one_le hA hA'
    have h2 : Cbox * k.Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hYpos.le
    linarith
  have hG0 : 0 ≤ G0 := le_trans (integral_nonneg (fun v => norm_nonneg (g v))) hψ.2.2.1
  have hG1 : 0 ≤ G1 := by
    have := hψ.2.2.2 1 one_pos
    rw [div_one] at this
    exact le_trans (integral_nonneg (fun v => norm_nonneg (g v))) this
  have hlog : 0 < Real.log (2 * k.Y) := Real.log_pos (by linarith)
  have hdec : 0 < L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) := by
    have a1 : 0 < L ^ (-A0) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hL) _
    have a2 : 0 < k.Y ^ (-(0.1 : ℝ)) := Real.rpow_pos_of_pos hYpos _
    positivity
  have hCone : 0 ≤ Clean.Cone Cbox G0 G1 := by
    unfold Clean.Cone; positivity
  have hC1le : CleanC1.C1const Cbox G0 G1 ≤ Clean.Cone Cbox G0 G1 := by
    unfold CleanC1.C1const Clean.Cone
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Cbox + 1) hG0, mul_nonneg hCpos.le hG1, hG1]
  have hdecay : CleanC1.decay k.Y L A0 =
      L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) := by
    unfold CleanC1.decay
    norm_num
  have h08 : (0.8 : ℝ) = 4 / 5 := by norm_num
  rw [h08] at hA8 hA'8
  -- Step 2: Outside
  have hOut : ∀ θ ∈ S, CleanC1.Outside L A0 k.Y θ := by
    intro θ hθ kk hk1 hkL h hgcd
    by_contra hcon
    apply hθ.2
    exact ⟨hθ.1.1, hθ.1.2, kk, h, hk1, hkL, hgcd, not_lt.mp hcon⟩
  -- Step 5: pointwise bound
  have hFb : ∀ θ ∈ S, IsBound (F θ)
      (Clean.Cone Cbox G0 G1 *
        (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))) := by
    intro θ hθ
    have hconst : k.Y⁻¹ * (CleanC1.C1const Cbox G0 G1 * k.Y * CleanC1.decay k.Y L A0)
        ≤ Clean.Cone Cbox G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) := by
      rw [hdecay]
      have : k.Y⁻¹ * (CleanC1.C1const Cbox G0 G1 * k.Y *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))) =
          CleanC1.C1const Cbox G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hC1le hdec.le
    rcases hε with rfl | rfl
    · have hW := hC1.2 hNB Cbox G0 G1 k.Y L A0 A A' θ k.ψ1 g
        ⟨hY, hL, hA0, hA, hA', hAA, hA8, hA'8, hOut θ hθ, hψ⟩
      have hR := isBound_smul k.Y⁻¹ (inv_nonneg.2 hYpos.le) _ _
        (isBound_reindex (sig1 A A') _ _ hW)
      have hF : F θ = (fun i j => ((k.Y⁻¹ : ℝ) : ℂ) *
          (CleanC1.W k.Y θ A A' k.ψ1) ((sig1 A A') i) ((sig1 A A') j)) := by
        funext κ l
        simp only [F, CleanC1.W, CleanC1.kernel, CleanC1.det, sig1, Equiv.coe_fn_mk, Count.det,
          CleanC2.e, BoxB3.e, one_mul]
        push_cast
        ring
      rw [hF]
      exact isBound_mono _ _ _ hR hconst
    · have hW := hC1.2 hNB Cbox G0 G1 k.Y L A0 A' A θ k.ψ1 g
        ⟨hY, hL, hA0, hA', hA, by rw [mul_comm]; exact hAA, hA'8, hA8, hOut θ hθ, hψ⟩
      have hR := isBound_smul k.Y⁻¹ (inv_nonneg.2 hYpos.le) _ _
        (isBound_reindex (sig2 A A') _ _ hW)
      have hF : F θ = (fun i j => ((k.Y⁻¹ : ℝ) : ℂ) *
          (CleanC1.W k.Y θ A' A k.ψ1) ((sig2 A A') i) ((sig2 A A') j)) := by
        funext κ l
        simp only [F, CleanC1.W, CleanC1.kernel, CleanC1.det, sig2, Equiv.coe_fn_mk, Count.det,
          CleanC2.e, BoxB3.e]
        have hd : ((-1 * (κ.1.1 * l.1.2 - κ.1.2 * l.1.1) : ℤ) : ℝ)
            = ((κ.1.2 * l.1.1 - κ.1.1 * l.1.2 : ℤ) : ℝ) := by push_cast; ring
        rw [hd]
        push_cast
        ring
      rw [hF]
      exact isBound_mono _ _ _ hR hconst
  -- Step 3 and conclusion via C2
  have hM0 : 0 ≤ Clean.Cone Cbox G0 G1 *
      (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) :=
    mul_nonneg hCone hdec.le
  have hmeas : MeasurableSet S := measurableSet_Ico.diff (measurableSet_M1 L A0 k.Y)
  have hsub : S ⊆ Set.Icc 0 1 := fun θ hθ => ⟨hθ.1.1, hθ.1.2.le⟩
  have hcont : ∀ κ l : Clean.boxR A A', ContinuousOn (fun θ : ℝ => F θ κ l) S := by
    intro κ l
    apply Continuous.continuousOn
    simp only [F, CleanC2.e]
    fun_prop
  rw [hE]
  exact hC2.2 (Clean.boxR A A') W S F _ hM0 hmeas hsub hcont hFb

end E0P

/-- The statement checked, with its axioms. -/
theorem E0Bound_of_C1_C2_CmpIdent :
    CleanC1.C1 → CleanC2.C2 → Clean.CmpIdent → Clean.E0Bound := E0P.main

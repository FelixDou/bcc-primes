import TypeIPlan

/-!
Audit of the TypeIPlan compositions . Fresh namespace.
Each theorem assumes exactly the frozen plan statements named in its hypotheses.
* n26 ProgressionEstimate ⟹ n11 TypeI.ApBody
* n24 LsReduction + n25 LsAbsorption ⟹ n12 TypeI.LsBody
* n27 ErrorIdentity + n31 WeightedTail ⟹ n13 TypeI.TypeIBody, with C2 = D + k
-/

namespace Audit885

open Finset TypeI TypeIPlan Dirty

theorem apBody_of_progression (h : TypeIPlan.ProgressionEstimate) : TypeI.ApBody := by
  intro K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨C, x0, -, -, hC⟩ := h K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  refine ⟨C, x0, ?_⟩
  intro x hx X hX f ξ γ y hB hV hnu hξ hγ hy1 hy2
  exact hC x hx X hX f ξ γ y hB hV (Or.inr hnu) hξ hγ hy1 hy2

theorem typeIBody_of_errorIdentity_weightedTail
    (hE : TypeIPlan.ErrorIdentity) (hW : TypeIPlan.WeightedTail) : TypeI.TypeIBody := by
  intro k hk
  obtain ⟨D, -, hD⟩ := hW k hk
  refine ⟨D + (k : ℝ), ?_⟩
  intro K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨C, x0, -, hx0, hC⟩ := hD K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  refine ⟨C, x0, ?_⟩
  intro x hx X hX f R0 ξ γ W lo hi hB hV hR1 hRf hξ hγ hlo hhi hWs hWb
  have hx2 : (2 : ℝ) ≤ x := le_trans hx0 hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  rw [hE X ⌊x ^ (9 / 20 : ℝ)⌋₊ W ν ξ γ lo hi R0 (by linarith) hWs]
  have key := hC x hx X hX f R0 ξ γ lo hi hB hV hR1 hRf hξ hγ hlo hhi
  calc ‖∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, W (j + 1) * tail X R0 ν ξ γ lo hi j‖
      ≤ ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, ‖W (j + 1) * tail X R0 ν ξ γ lo hi j‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, ‖W (j + 1)‖ * ‖tail X R0 ν ξ γ lo hi j‖ := by
        simp only [norm_mul]
    _ ≤ ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
          ((tau k (j + 1) : ℝ) * Real.log x ^ (k : ℝ)) * ‖tail X R0 ν ξ γ lo hi j‖ := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hWb _) (norm_nonneg _)
    _ = Real.log x ^ (k : ℝ) *
          ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
    _ ≤ Real.log x ^ (k : ℝ) * (C * x * Real.log x ^ D * R0 ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hL.le _)
    _ = C * x * Real.log x ^ (D + (k : ℝ)) * R0 ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_add hL]
        ring

theorem lsBody_of_reduction_absorption
    (hR : TypeIPlan.LsReduction) (hA : TypeIPlan.LsAbsorption) : TypeI.LsBody := by
  intro K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨C1, x1, hC1, hx1, h1⟩ := hR K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨C2, x2, hC2, -, h2⟩ := hA K0 θ hK0 hθ0 hθ1
  refine ⟨C1 * C2, max x1 x2, ?_⟩
  intro x hx X hX f R ξ γ lo hi hB hR1 hξ hγ hlo hhi
  have hx1' : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2' : x2 ≤ x := le_trans (le_max_right _ _) hx
  have hxx : (2 : ℝ) ≤ x := le_trans hx1 hx1'
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hf1 : 1 ≤ f := hB.1
  have h3 : 0 ≤ Real.log x ^ (3 : ℝ) := Real.rpow_nonneg hL.le _
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr (by linarith)
  have hfp : 0 ≤ f ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hRHS : 0 ≤ C1 * C2 * x * Real.log x ^ (3 : ℝ) * (R⁻¹ + f ^ (-(1 / 2 : ℝ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1.le hC2.le) (by linarith)) h3)
      (add_nonneg hRi hfp)
  show lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi ≤ _
  by_cases hRx : R ≤ x ^ (9 / 20 : ℝ)
  · by_cases hne : Nonempty ((i : Fin X.K) → {p : ℕ // p ∈ P X i})
    · obtain ⟨a⟩ := hne
      have hK : 0 < X.K := by omega
      have hp := hB.2.2 ⟨0, hK⟩ (a ⟨0, hK⟩).1 (a ⟨0, hK⟩).2
      have hfcap : f ≤ Real.exp (Real.log x ^ θ) := le_trans hp.1.le hp.2
      have e1 := h1 x hx1' X hX f R ξ γ lo hi hB hR1 hRx hξ hγ hlo hhi
      have e2 := h2 x hx2' f R hf1 hfcap hR1 hRx
      calc lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi
          ≤ C1 * Real.log x ^ (3 : ℝ) *
              (R * Real.sqrt x + Real.sqrt (x * Real.exp ((K0 : ℝ) * Real.log x ^ θ)) +
                x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹) := e1
        _ ≤ C1 * Real.log x ^ (3 : ℝ) * (C2 * x * (R⁻¹ + f ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg hC1.le h3)
        _ = C1 * C2 * x * Real.log x ^ (3 : ℝ) * (R⁻¹ + f ^ (-(1 / 2 : ℝ))) := by ring
    · have hF : ∀ N, Fb X ξ γ N = 0 := by
        intro N
        have : IsEmpty ((i : Fin X.K) → {p : ℕ // p ∈ P X i}) := not_nonempty_iff.mp hne
        unfold Fb
        simp
      have h0 : lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi = 0 := by
        unfold lsMass
        apply sum_eq_zero
        intro j _
        apply mul_eq_zero_of_right
        apply sum_eq_zero
        intro χ _
        simp [hF]
      rw [h0]
      exact hRHS
  · replace hRx := lt_of_not_ge hRx
    have h0 : lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi = 0 := by
      unfold lsMass
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro χ hχ
      rw [mem_filter] at hχ
      exfalso
      have hjle : ((j + 1 : ℕ) : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
        have hj' : j + 1 ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := hj
        calc ((j + 1 : ℕ) : ℝ) ≤ (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hj'
          _ ≤ x ^ (9 / 20 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      have hc : χ.conductor ≤ j + 1 :=
        Nat.le_of_dvd (Nat.succ_pos j) (DirichletCharacter.conductor_dvd_level χ)
      have hc' : (χ.conductor : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      linarith [hχ.2.1]
    rw [h0]
    exact hRHS

end Audit885

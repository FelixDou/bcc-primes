import TypeIPieces972
noncomputable section
open Classical Finset
namespace F993MainBound

theorem primitive_count_le_modulus (r : ℕ) [NeZero r] :
    ((univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)).card ≤ r := by
  have hc : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact (Finset.card_filter_le _ _).trans (by simpa [hc] using Nat.totient_le r)

theorem main : CofTypeI959.MainBound := by
  intro X Q lo hi W ξ γ ν R V F hR hV hF hVr hFb
  have hR0 : 0 ≤ R := by linarith
  have hfloor : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0
  have hchar : ∀ j ∈ range ⌊R⌋₊, ∀ ψ : DirichletCharacter ℂ (j + 1),
      ‖(starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
          ∑ N ∈ Icc lo hi, TypeI.Fb X ξ γ N * ψ (N : ZMod (j + 1)) * TypeI.Vr Q W (j + 1) N‖ ≤ F * V := by
    intro j hj ψ
    have hjn : j + 1 ∈ Icc 1 ⌊R⌋₊ := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
    have hs : ‖∑ N ∈ Icc lo hi, TypeI.Fb X ξ γ N * ψ (N : ZMod (j + 1)) * TypeI.Vr Q W (j + 1) N‖ ≤ F * V := by
      calc
        _ ≤ ∑ N ∈ Icc lo hi, ‖TypeI.Fb X ξ γ N * ψ (N : ZMod (j + 1)) * TypeI.Vr Q W (j + 1) N‖ := norm_sum_le _ _
        _ ≤ ∑ N ∈ Icc lo hi, ‖TypeI.Fb X ξ γ N‖ * V := by
          apply sum_le_sum
          intro N hN
          rw [norm_mul, norm_mul]
          calc
            _ ≤ (‖TypeI.Fb X ξ γ N‖ * 1) * V :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) (norm_nonneg _))
                (hVr (j + 1) hjn N hN) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        _ = (∑ N ∈ Icc lo hi, ‖TypeI.Fb X ξ γ N‖) * V := (sum_mul _ _ _).symm
        _ ≤ F * V := mul_le_mul_of_nonneg_right hFb hV
    have hconj : ‖(starRingEnd ℂ) (ψ (ν : ZMod (j + 1)))‖ ≤ 1 := by
      simpa using ψ.norm_le_one (ν : ZMod (j + 1))
    rw [norm_mul]
    exact (mul_le_mul hconj hs (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  unfold TypeI.TMain
  calc
    _ ≤ ∑ j ∈ range ⌊R⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
          ‖(starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
            ∑ N ∈ Icc lo hi, TypeI.Fb X ξ γ N * ψ (N : ZMod (j + 1)) * TypeI.Vr Q W (j + 1) N‖ := by
      exact (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ j ∈ range ⌊R⌋₊, R * (F * V) := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive), F * V :=
          sum_le_sum (fun ψ _ => hchar j hj ψ)
        _ = (((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℝ) * (F * V) := by simp
        _ ≤ (j + 1 : ℕ) * (F * V) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hF hV)
          exact_mod_cast primitive_count_le_modulus (j + 1)
        _ ≤ R * (F * V) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hF hV)
          have hjr : (j + 1 : ℝ) ≤ (⌊R⌋₊ : ℝ) := by
            exact_mod_cast (by have := mem_range.mp hj; omega : j + 1 ≤ ⌊R⌋₊)
          simpa only [Nat.cast_add, Nat.cast_one] using hjr.trans hfloor
    _ = (⌊R⌋₊ : ℝ) * (R * (F * V)) := by simp
    _ ≤ R * (R * (F * V)) := mul_le_mul_of_nonneg_right hfloor (by positivity)
    _ = R ^ 2 * F * V := by ring

end F993MainBound

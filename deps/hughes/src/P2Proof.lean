import P2Entries

namespace P2
open Reg Clean Matrix

/-- The frozen P2, with no premises beyond its own definition. -/
theorem sharedDecomp : Clean.SharedDecomp := by
  classical
  intro D AAA M hM hsupp hblocks
  refine ⟨hM, fun x => ?_⟩
  let c : ℝ := ((D.J : ℝ) + 1) ^ D.K
  have hc : 0 < c := by dsimp [c]; positivity
  have hcast : ((D.J : ℂ) + 1) ^ D.K = (c : ℂ) := by simp [c]
  have hnorm : ‖((D.J : ℂ) + 1) ^ D.K‖ = c := by
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hc.le]
  let u (H : Shared D) : Above D H.1 → ℂ :=
    TH D AAA H.1 *ᵥ (fun t : Above D H.1 => x t.1)
  have hcard (s : State D) : (Fintype.card (Inc D s) : ℝ) ≤ c := by
    dsimp [c]
    exact_mod_cast card_inc_le D s
  have hr (s : State D) :
      c ^ 2 * ‖(Nmat D AAA *ᵥ x) s‖ ^ 2 ≤
        c * ∑ H : Inc D s, ‖u H.1 ⟨s, H.2⟩‖ ^ 2 := by
    calc
      c ^ 2 * ‖(Nmat D AAA *ᵥ x) s‖ ^ 2 =
          ‖((D.J : ℂ) + 1) ^ D.K * (Nmat D AAA *ᵥ x) s‖ ^ 2 := by
            rw [norm_mul, hnorm, mul_pow]
      _ = ‖∑ H : Inc D s, u H.1 ⟨s, H.2⟩‖ ^ 2 := by
        rw [row_identity D AAA hsupp x s]
      _ ≤ (Fintype.card (Inc D s) : ℝ) *
          ∑ H : Inc D s, ‖u H.1 ⟨s, H.2⟩‖ ^ 2 := norm_sum_sq _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcard s)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hout : c ^ 2 * normSq (Nmat D AAA *ᵥ x) ≤
      c * ∑ H : Shared D, normSq (u H) := by
    calc
      c ^ 2 * normSq (Nmat D AAA *ᵥ x) =
          ∑ s : State D, c ^ 2 * ‖(Nmat D AAA *ᵥ x) s‖ ^ 2 := by
            rw [normSq, Finset.mul_sum]
      _ ≤ ∑ s : State D, c * ∑ H : Inc D s, ‖u H.1 ⟨s, H.2⟩‖ ^ 2 :=
        Finset.sum_le_sum (fun s _ => hr s)
      _ = c * ∑ H : Shared D, normSq (u H) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (sum_incidence D (fun H s => ‖u H s‖ ^ 2)).symm
  have hin : (∑ H : Shared D, normSq (u H)) ≤ M ^ 2 * (c * normSq x) := by
    calc
      (∑ H : Shared D, normSq (u H)) ≤
          ∑ H : Shared D, M ^ 2 * normSq (fun t : Above D H.1 => x t.1) :=
        Finset.sum_le_sum (fun H _ => (hblocks H.1 H.2).2 _)
      _ = M ^ 2 * ∑ H : Shared D, normSq (fun t : Above D H.1 => x t.1) := by
        rw [Finset.mul_sum]
      _ ≤ M ^ 2 * (c * normSq x) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
        simpa [c] using restriction_energy D x
  have hfinal : c ^ 2 * normSq (Nmat D AAA *ᵥ x) ≤ c ^ 2 * (M ^ 2 * normSq x) := by
    calc
      _ ≤ c * ∑ H : Shared D, normSq (u H) := hout
      _ ≤ c * (M ^ 2 * (c * normSq x)) := mul_le_mul_of_nonneg_left hin hc.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfinal (sq_pos_of_pos hc)

end P2

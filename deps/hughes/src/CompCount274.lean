import CountT1

namespace Dirty.CompCount274
open Count
noncomputable section
open Classical

/-- Count a window of quotient values; zero divisors are harmless. -/
theorem window_count (hT : Count.T1) (rho : ℝ) (P : PositionSet rho)
    (z : Vec) (hz : z ∈ P.points) (D : ℤ) (T : ℝ) (hT0 : 0 ≤ T) :
    (((P.points.filter (fun w => D ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ T)).card : ℕ) : ℝ)
      ≤ 16 * (2 * T + 1) := by
  let Q : Finset ℤ := Finset.Icc (-⌊T⌋) ⌊T⌋
  let S : Finset Vec := P.points.filter (fun w => D ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ T)
  have hin : S ⊆ Q.biUnion (fun j => detFiber P z (D * j)) := by
    intro w hw
    obtain ⟨hp, hd, hb⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_biUnion.mpr
    refine ⟨det z w / D, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      have hu : det z w / D ≤ ⌊T⌋ := Int.le_floor.mpr (le_trans (le_abs_self _) hb)
      have hl : -(det z w / D) ≤ ⌊T⌋ := by
        apply Int.le_floor.mpr
        push_cast
        exact le_trans (neg_le_abs _) hb
      exact ⟨by omega, hu⟩
    · apply Finset.mem_filter.mpr
      exact ⟨hp, (Int.mul_ediv_cancel' hd).symm⟩
  have hc : S.card ≤ Q.card * 16 := calc
    S.card ≤ (Q.biUnion (fun j => detFiber P z (D * j))).card := Finset.card_le_card hin
    _ ≤ ∑ j ∈ Q, (detFiber P z (D * j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Q, 16 := Finset.sum_le_sum (fun j _ => hT.2 rho P z hz (D*j))
    _ = Q.card * 16 := by simp
  have hf : 0 ≤ ⌊T⌋ := Int.floor_nonneg.mpr hT0
  have hqZ : (Q.card : ℤ) = 2 * ⌊T⌋ + 1 := by
    dsimp [Q]
    rw [Int.card_Icc_of_le (a := -⌊T⌋) (b := ⌊T⌋) (by omega)]
    ring
  have hqR : (Q.card : ℝ) = 2 * (⌊T⌋ : ℝ) + 1 := by exact_mod_cast hqZ
  have hq : (Q.card : ℝ) ≤ 2 * T + 1 := by
    rw [hqR]
    linarith [Int.floor_le T]
  change (S.card : ℝ) ≤ _
  have hcR : (S.card : ℝ) ≤ (Q.card : ℝ) * 16 := by exact_mod_cast hc
  nlinarith

end
end Dirty.CompCount274

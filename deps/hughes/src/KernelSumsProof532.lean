import KernelMeasure532
import KernelRows532

namespace KernelSumsProof532
open Count Dirty RootEdge487 KernelMeasure532 KernelRows532
open scoped BigOperators

theorem kernelSums : KernelSums := by
  classical
  intro k L A0 ηm ψm T0 ρ Z D a b hL _hA0 hY hD hη hψ hsupp hcmp rev
  have hL0 : 0 ≤ L := by linarith
  have hY0 : 0 < k.Y := by linarith
  have hM : 0 ≤ ηm ^ 2 * max ψm 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have hV : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hL0 _
  have hC : 0 ≤ 4 * L ^ (3 * A0) / k.Y := by positivity
  have hc : ∀ n, ‖k.cmp n‖ ≤ 4 * L ^ (3 * A0) / k.Y := by
    intro n
    rw [hcmp]
    exact cmpBound_sharp L A0 k.Y n hL0 (le_of_lt hY0)
  constructor
  · convert sum_one_fibre Z (fun z => ‖modelK k false rev e1 z D a b‖)
      (ηm ^ 2 * max ψm 0) ((D : ℤ) * ((b : ℤ) - a)) hM
      (fun z _ => model_raw_bound k ηm ψm D a b hD hη hψ rev z)
      (fun z _ => model_raw_support k D a b rev z) using 1 <;> ring
  · let N : ℤ := ⌊max T0 0 * k.Y⌋
    let I : Finset ℤ := Finset.Icc (-N) N
    have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (mul_nonneg (le_max_right _ _) (le_of_lt hY0))
    have hNl : (N : ℝ) ≤ max T0 0 * k.Y := Int.floor_le _
    have hcard : (I.card : ℝ) ≤ (2 * max T0 0 + 1) * k.Y := by
      have heZ : (I.card : ℤ) = 2 * N + 1 := by
        change ((Finset.Icc (-N) N).card : ℤ) = 2 * N + 1
        rw [Int.card_Icc_of_le (a := -N) (b := N) (by omega)]
        ring
      have he : (I.card : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast heZ
      rw [he]
      nlinarith
    have hsupport : ∀ z ∈ Z.points, ‖modelK k true rev e1 z D a b‖ ≠ 0 →
        ∃ u ∈ I, z.2 = (D : ℤ) * u := by
      intro z hz hn
      obtain ⟨u, hu, hb⟩ := model_comp_support k T0 D a b hY hsupp rev z hn
      refine ⟨u, ?_, hu⟩
      apply Finset.mem_Icc.mpr
      have hh := abs_le.mp hb
      have hp : u ≤ N := Int.le_floor.mpr hh.2
      have hm : -u ≤ N := Int.le_floor.mpr (by push_cast; linarith [hh.1])
      omega
    have hrow := sum_many_fibres Z (fun z => ‖modelK k true rev e1 z D a b‖)
      ((ηm ^ 2 * max ψm 0) * (4 * L ^ (3 * A0) / k.Y)) I (D : ℤ)
      (mul_nonneg hM hC) (fun _ => norm_nonneg _)
      (fun z _ => model_comp_bound k ηm ψm _ D a b hD hη hψ hC hc rev z) hsupport
    calc
      (∑ z ∈ Z.points, ‖modelK k true rev e1 z D a b‖) ≤
          (I.card : ℝ) * (16 * ((ηm ^ 2 * max ψm 0) * (4 * L ^ (3*A0) / k.Y))) := hrow
      _ ≤ ((2 * max T0 0 + 1) * k.Y) *
          (16 * ((ηm ^ 2 * max ψm 0) * (4 * L ^ (3*A0) / k.Y))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 64 * (2 * max T0 0 + 1) * ηm ^ 2 * max ψm 0 * L ^ (3*A0) := by
        field_simp [ne_of_gt hY0]
        <;> ring

end KernelSumsProof532

import TypeIPieces972
noncomputable section
namespace F993CorrectionCertA
theorem tail_factor (p : Real) : 4*(p-1)^2-p^2 = (p-2)*(3*p-2) := by ring
end F993CorrectionCertA

noncomputable section
open Classical Finset Real
namespace F993CorrectionA
theorem square_reciprocal_tail (Z : ℝ) (S : Finset ℕ) (hZ : 2 ≤ Z)
    (hS : ∀ p ∈ S, Z < (p : ℝ)) :
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 2 / Z := by
  let K := ⌊Z⌋₊
  let B := max K (S.sup id)
  have hK2 : 2 ≤ K := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ Z)).mpr hZ
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hp2 (p : ℕ) (hp : p ∈ S) : 2 ≤ p := by
    have h := hS p hp
    have : (2 : ℝ) < p := hZ.trans_lt h
    exact_mod_cast this.le
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (S : Set ℕ) := by
    intro p hp q hq heq
    change p - 1 = q - 1 at heq
    have := hp2 p hp
    have := hp2 q hq
    omega
  have hsub : S.image (fun p => p - 1) ⊆ Icc K B := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    have hpk : K < p := (Nat.floor_lt (by linarith : (0 : ℝ) ≤ Z)).mpr (hS p hp)
    have hpb : p ≤ B := (Finset.le_sup (f := id) hp).trans (le_max_right _ _)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm (p : ℕ) (hp : p ∈ S) :
      1 / (p : ℝ) ^ 2 ≤ ((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹ := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2 p hp
    have hp0 : 0 < (p : ℝ) := by linarith
    rw [Nat.cast_sub (by have := hp2 p hp; omega)]
    push_cast
    rw [show (p : ℝ) - 1 + 1 = (p : ℝ) by ring]
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have heq : ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [hp0.ne', hp1.ne']
      <;> ring
    rw [heq]
    exact one_div_le_one_div_of_le (mul_pos hp0 hp1) (by nlinarith)
  have htel : (∑ j ∈ Icc K B, ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹)) =
      (K : ℝ)⁻¹ - ((B : ℝ) + 1)⁻¹ := by
    have h := Finset.sum_Icc_sub (show K ≤ B from le_max_left _ _) (fun j => (j : ℝ)⁻¹)
    push_cast at h
    have heq : (∑ j ∈ Icc K B, ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹)) =
        -(∑ j ∈ Icc K B, (((j : ℝ) + 1)⁻¹ - (j : ℝ)⁻¹)) := by
      rw [← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [heq, h]
    ring
  have hfloor : Z ≤ 2 * (K : ℝ) := by
    have hz := Nat.lt_floor_add_one Z
    have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    dsimp [K] at *
    linarith
  calc
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤
        ∑ p ∈ S, (((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹) := sum_le_sum hterm
    _ = ∑ j ∈ S.image (fun p : ℕ => p - 1), (((j : ℕ) : ℝ)⁻¹ - (((j : ℕ) : ℝ) + 1)⁻¹) :=
      (Finset.sum_image (f := fun j : ℕ => (j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹) hinj).symm
    _ ≤ ∑ j ∈ Icc K B, ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro j hj _
      have hj0 : (0 : ℝ) < j := by
        have := (mem_Icc.mp hj).1
        exact_mod_cast (by omega : 0 < j)
      exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) hj0).mpr (by linarith))
    _ ≤ (K : ℝ)⁻¹ := by
      rw [htel]
      have : 0 ≤ ((B : ℝ) + 1)⁻¹ := by positivity
      linarith
    _ ≤ 2 / Z := (le_div_iff₀ (by linarith : (0 : ℝ) < Z)).mpr (by
      have := (div_le_iff₀ hKpos).mpr hfloor
      simpa only [div_eq_mul_inv, mul_comm] using this)


theorem offset_tail (Z : ℝ) (S : Finset ℕ) (hZ : 2 ≤ Z)
    (hS : ∀ p ∈ S, Z < (p : ℝ)) :
    (∑ p ∈ S, 1/((p : ℝ)-1)^2) ≤ 8/Z := by
  have hterm (p : ℕ) (hp : p ∈ S) : 1/((p : ℝ)-1)^2 ≤ 4/(p : ℝ)^2 := by
    have hp2 : (2 : ℝ) ≤ p := hZ.trans (hS p hp).le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : 0 < (p : ℝ)-1 := by linarith
    apply (div_le_div_iff₀ (sq_pos_of_pos hp1) (sq_pos_of_pos hp0)).mpr
    have hc := F993CorrectionCertA.tail_factor (p : ℝ)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p-2) (by linarith : (0 : ℝ) ≤ 3*p-2)]
  calc
    _ ≤ ∑ p ∈ S, 4/(p : ℝ)^2 := sum_le_sum hterm
    _ = 4*(∑ p ∈ S, 1/(p : ℝ)^2) := by rw [mul_sum]; apply sum_congr rfl; intro p hp; ring
    _ ≤ 4*(2/Z) := mul_le_mul_of_nonneg_left (square_reciprocal_tail Z S hZ hS) (by norm_num)
    _ = 8/Z := by ring
end F993CorrectionA

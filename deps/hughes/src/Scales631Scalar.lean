import Scales631Finite

namespace Scales631

lemma absorption (a s : ℝ) (ha : 1 ≤ a) (hs : s < 1) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → a * L ^ s ≤ L := by
  let L0 : ℝ := a ^ ((1 - s)⁻¹)
  have hs0 : 0 < 1 - s := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hL01 : 1 ≤ L0 := Real.one_le_rpow ha (inv_nonneg.mpr hs0.le)
  refine ⟨L0, hL01, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := hL01.trans hL
  have hL0 : 0 < L := by linarith
  have hap : a ≤ L ^ (1-s) := by
    calc
      a = L0 ^ (1-s) := (Real.rpow_inv_rpow ha0 (ne_of_gt hs0)).symm
      _ ≤ L ^ (1-s) := Real.rpow_le_rpow (by linarith) hL hs0.le
  calc
    a * L ^ s ≤ L ^ (1-s) * L ^ s := mul_le_mul_of_nonneg_right hap (Real.rpow_nonneg hL0.le _)
    _ = L ^ ((1-s)+s) := (Real.rpow_add hL0 _ _).symm
    _ = L := by rw [sub_add_cancel, Real.rpow_one]

lemma scalar_scales (K : ℕ) (κ θ C : ℝ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hs : θ + κ < 1) (hC : 0 ≤ C) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → ∀ J : ℕ, (J : ℝ) ≤ L ^ κ →
      ∃ n : ℕ, (n : ℝ) ≤ L ∧
        (K : ℝ) * (J + 1) * L ^ θ < (n : ℝ) * Real.log 2 ∧
        (n : ℝ) * Real.log 2 + C * L ^ θ ≤ L / 6 := by
  let a : ℝ := 6 * (1 + 2 * K + C)
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have ha : 1 ≤ a := by dsimp [a]; linarith
  obtain ⟨L0, hL01, habs⟩ := absorption a (θ+κ) ha hs
  refine ⟨L0, hL01, ?_⟩
  intro L hL J hJ
  have hL1 : 1 ≤ L := hL01.trans hL
  have hLpos : 0 < L := by linarith
  have hθ0 : 0 ≤ L ^ θ := Real.rpow_nonneg hLpos.le _
  have hκ1 : 1 ≤ L ^ κ := Real.one_le_rpow hL1 hκ.le
  have hs1 : 1 ≤ L ^ (θ+κ) := Real.one_le_rpow hL1 (by linarith)
  have hθs : L ^ θ ≤ L ^ (θ+κ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  let S : ℝ := (K : ℝ) * (J + 1) * L ^ θ
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hScap : S ≤ 2 * K * L ^ (θ+κ) := by
    have hJcap : (J : ℝ) + 1 ≤ 2 * L ^ κ := by linarith
    have hm := mul_le_mul_of_nonneg_left hJcap hK
    have hm2 := mul_le_mul_of_nonneg_right hm hθ0
    calc
      S ≤ (K : ℝ) * (2 * L ^ κ) * L ^ θ := hm2
      _ = 2 * K * L ^ (θ+κ) := by rw [Real.rpow_add hLpos]; ring
  have hlog0 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hloglo : (1/6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hloghi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  let n : ℕ := ⌊S / Real.log 2⌋₊ + 1
  have hstrict : S < (n : ℝ) * Real.log 2 := by
    have hf := Nat.lt_floor_add_one (S / Real.log 2)
    have hf' : S / Real.log 2 < (n : ℝ) := by simpa [n] using hf
    exact (div_lt_iff₀ hlog0).mp hf'
  have hupper : (n : ℝ) * Real.log 2 ≤ S + Real.log 2 := by
    have hf := Nat.floor_le (div_nonneg hS0 hlog0.le)
    have hf' : (n : ℝ) - 1 ≤ S / Real.log 2 := by simpa [n] using hf
    have hm := (le_div_iff₀ hlog0).mp hf'
    nlinarith only [hm]
  have hbudget : (n : ℝ) * Real.log 2 + C * L ^ θ ≤ L / 6 := by
    have hmul := mul_le_mul_of_nonneg_left hθs hC
    have hab := habs L hL
    dsimp [a] at hab
    nlinarith only [hupper, hScap, hmul, hloghi, hs1, hab]
  have hnL : (n : ℝ) ≤ L := by
    have hcpos : 0 ≤ C * L ^ θ := mul_nonneg hC hθ0
    have hmul := mul_le_mul_of_nonneg_left hloglo (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith only [hbudget, hcpos, hmul]
  exact ⟨n, hnL, hstrict, hbudget⟩

end Scales631

import RoughPins

/-! Proof of the pin `RoughPins.SmallU` (Rough n11). -/

namespace PinSmallU922

/-- `R_Z(1) = 1`. -/
theorem rz_one' (Z : ℝ) : ArcsMS.RZ Z 1 = 1 := by
  unfold ArcsMS.RZ
  rw [ite_eq_left]
  intro p hp
  simp at hp

/-- `R_Z(d) = 0` for `2 ≤ d ≤ Z`: the least prime factor of `d` is at most `d ≤ Z`. -/
theorem rz_zero_of_le' {Z : ℝ} {d : ℕ} (hd1 : d ≠ 1) (hd0 : d ≠ 0) (hdZ : (d : ℝ) ≤ Z) :
    ArcsMS.RZ Z d = 0 := by
  unfold ArcsMS.RZ
  rw [ite_eq_right]
  intro h
  have hp : (Nat.minFac d).Prime := Nat.minFac_prime hd1
  have hmem : Nat.minFac d ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd d, hd0⟩
  have h1 := h _ hmem
  have h2 : (Nat.minFac d : ℝ) ≤ d := by exact_mod_cast Nat.minFac_le (Nat.pos_of_ne_zero hd0)
  linarith

theorem smallU : RoughPins.SmallU := by
  refine ⟨?_, ?_, ?_⟩
  · intro x κ N hx hUZ
    unfold Rough.Dsum
    have hU1 : (1 : ℝ) ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx (by norm_num)
    have h1mem : (1 : ℕ) ∈ (Finset.Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_refl 1, ?_⟩, Nat.coprime_one_left N⟩
      exact Nat.le_floor (by simpa using hU1)
    rw [Finset.sum_eq_single_of_mem 1 h1mem]
    · rw [rz_one']
      simp
    · intro b hb hb1
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      have hbU : (b : ℝ) ≤ x ^ (1 / 5 : ℝ) := (Nat.le_floor_iff' hb0).mp hb.1.2
      rw [rz_zero_of_le' hb1 hb0 (hbU.trans hUZ)]
      simp
  · intro x κ N hUZ
    unfold Rough.Esum
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    by_cases hb1 : b = 1
    · subst hb1
      simp
    · have hb0 : b ≠ 0 := by omega
      have hbU : (b : ℝ) ≤ x ^ (1 / 5 : ℝ) := (Nat.le_floor_iff' hb0).mp hb.1.2
      rw [rz_zero_of_le' hb1 hb0 (hbU.trans hUZ)]
      simp
  · intro κ N
    have h0 : (0 : ℝ) ^ (1 / 5 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [h0]
      unfold Rough.Zc
      exact (Real.exp_pos _).le
    · unfold Rough.Dsum
      rw [h0, Nat.floor_zero]
      simp

end PinSmallU922

import VsumDefs

namespace Band

theorem mem_band (c w : ℝ) (p : ℕ) :
    p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ↔
      p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w) := by
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.exp_pos _).le]
  tauto

theorem pin2 : ∀ c w : ℝ, c = 2 → w = Real.log 7 / 2 →
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) = {3, 5, 7} := by
  rintro c w rfl rfl
  have h7 : Real.exp (2 * (Real.log 7 / 2)) = 7 := by
    rw [show (2 : ℝ) * (Real.log 7 / 2) = Real.log 7 by ring, Real.exp_log (by norm_num)]
  have he2 : Real.exp (Real.log 7 / 2) * Real.exp (Real.log 7 / 2) = 7 := by
    rw [← Real.exp_add, show Real.log 7 / 2 + Real.log 7 / 2 = Real.log 7 by ring,
      Real.exp_log (by norm_num)]
  have hepos : 0 < Real.exp (Real.log 7 / 2) := Real.exp_pos _
  have hlo : (2 : ℝ) < Real.exp (Real.log 7 / 2) := by nlinarith
  have hhi : Real.exp (Real.log 7 / 2) < 3 := by nlinarith
  ext p
  rw [mem_band, h7]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    have hp7 : p ≤ 7 := by exact_mod_cast h2
    have hp3 : 3 ≤ p := by
      by_contra h
      push Not at h
      have : (p : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp h
      linarith
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith

theorem pin3 : ∀ c w : ℝ, c = 2 → w = Real.log 5 →
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) = {7, 11, 13, 17, 19, 23} := by
  rintro c w rfl rfl
  have h5 : Real.exp (Real.log 5) = 5 := Real.exp_log (by norm_num)
  have h25 : Real.exp (2 * Real.log 5) = 25 := by
    rw [two_mul, Real.exp_add, h5]; norm_num
  ext p
  rw [mem_band, h5, h25]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    have hp25 : p ≤ 25 := by exact_mod_cast h2
    have hp5 : 5 < p := by exact_mod_cast h1
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

theorem val_log7 : Vsum 2 (Real.log 7 / 2) = 1 / 3 + 1 / 5 + 1 / 7 := by
  rw [Vsum, pin2 2 (Real.log 7 / 2) rfl rfl]
  simp
  norm_num

theorem val_log5 :
    Vsum 2 (Real.log 5) = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 := by
  rw [Vsum, pin3 2 (Real.log 5) rfl rfl]
  simp
  norm_num

theorem nonvac : Vsum 2 (Real.log 5) ≠ 0 := by
  rw [val_log5]; norm_num

theorem empty_band (c w : ℝ) (h : c * w ≤ w) : Vsum c w = 0 := by
  rw [Vsum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [mem_band] at hp
  obtain ⟨_, h1, h2⟩ := hp
  have : Real.exp (c * w) ≤ Real.exp w := Real.exp_le_exp.mpr h
  exfalso
  linarith

theorem nonneg (c w : ℝ) : 0 ≤ Vsum c w :=
  Finset.sum_nonneg (fun p _ => by positivity)

theorem val_neg : Vsum (-2) (-(Real.log 7 / 2)) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 := by
  have h7 : Real.exp ((-2) * (-(Real.log 7 / 2))) = 7 := by
    rw [show (-2 : ℝ) * (-(Real.log 7 / 2)) = Real.log 7 by ring, Real.exp_log (by norm_num)]
  have hlt : Real.exp (-(Real.log 7 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 7)
    linarith
  have hset : (Finset.range (⌊Real.exp ((-2) * (-(Real.log 7 / 2)))⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (-(Real.log 7 / 2)) < (p : ℝ)) = {2, 3, 5, 7} := by
    ext p
    rw [mem_band, h7]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, h1, h2⟩
      have hp7 : p ≤ 7 := by exact_mod_cast h2
      interval_cases p <;> revert hp <;> norm_num
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
  rw [Vsum, hset]
  simp
  norm_num

theorem vsumPins : VsumPins :=
  ⟨fun _ _ => rfl, mem_band, pin2, pin3, nonvac, val_log7, val_log5, empty_band, nonneg, val_neg⟩

end Band

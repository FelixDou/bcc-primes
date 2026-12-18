import EndWindow577

/-! Proof of `EngineEndPlan.Window` (paper line 1031): for `1 ≤ D < 2^n`, exactly one `j < n`
(namely `j = Nat.log 2 D`) has `2^j ≤ D < 2·2^j`, and its term is `2^-j · 2^j / D = 1/D`. -/

namespace EngineEndWindow588

/-- The real window `2^j ≤ D < 2·2^j` is the natural-number window `2^j ≤ D < 2^(j+1)`. -/
theorem window_iff (j D : ℕ) :
    ((2 : ℝ) ^ j ≤ D ∧ (D : ℝ) < 2 * 2 ^ j) ↔ (2 ^ j ≤ D ∧ D < 2 ^ (j + 1)) := by
  have e1 : ((2 : ℝ) ^ j ≤ D) ↔ 2 ^ j ≤ D := by
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  have e2 : ((D : ℝ) < 2 * 2 ^ j) ↔ D < 2 ^ (j + 1) := by
    rw [pow_succ, mul_comm (2 ^ j) 2]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  rw [e1, e2]

theorem window : EngineEndPlan.Window := by
  intro n D hD hDn
  have hD0 : D ≠ 0 := by omega
  have hlo : 2 ^ Nat.log 2 D ≤ D := Nat.pow_log_le_self 2 hD0
  have hhi : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hjn : Nat.log 2 D < n := Nat.log_lt_of_lt_pow hD0 hDn
  rw [Finset.sum_eq_single_of_mem (Nat.log 2 D) (Finset.mem_range.2 hjn)]
  · rw [ite_eq_left ((window_iff _ _).2 ⟨hlo, hhi⟩)]
    have h2 : (2 : ℝ) ^ Nat.log 2 D ≠ 0 := by positivity
    have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
    field_simp
  · intro j _ hne
    have hc : ¬((2 : ℝ) ^ j ≤ D ∧ (D : ℝ) < 2 * 2 ^ j) := by
      intro hc
      obtain ⟨h1, h2⟩ := (window_iff _ _).1 hc
      exact hne (Nat.log_eq_of_pow_le_of_lt_pow h1 h2).symm
    rw [ite_eq_right hc, mul_zero, mul_zero]

end EngineEndWindow588

import Pins1093D

/-! Conjuncts BH139..BH144 of `Cof2PlanPins2.PlanDefsPins` (n99), for every fixture `P`, `W`. -/

namespace Pins1093

open Cof2Plan Finset

theorem thr (t : ℝ) (m : ℕ) (h1 : (m : ℝ) - 1 ≤ t) (h2 : t < m) (p : ℕ) : t < (p : ℝ) ↔ m ≤ p := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : (p : ℝ) + 1 ≤ m := by exact_mod_cast hc
    linarith
  · intro h
    have : (m : ℝ) ≤ p := by exact_mod_cast h
    linarith

theorem log2_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem log16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
theorem exp_half_lt2 : Real.exp (1 / 2) < 2 := by
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.log_two_gt_d9]
theorem exp_16th_lt2 : Real.exp (1 / 16) < 2 := by
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.log_two_gt_d9]
theorem log5_le : Real.log 5 ≤ 4 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
theorem log5_gt1 : 1 < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [e_lt3]
theorem log92_le : Real.log (9 / 2) ≤ 7 / 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 2); linarith

section
variable (P : Count.PositionSet 0) (W : Count.CompanionChoice P)

theorem BH139 : BandHyp (Real.log 5 / Real.log 2) 1 (Real.log 2 / Real.log 16) (Real.exp 16)
    (⟨1, 0, (fun _ => {3, 5}), (fun _ => Real.log 2), 0, P, W⟩ : Dirty.Data) := by
  have hc : Real.log 5 / Real.log 2 * Real.log 2 = Real.log 5 := div_mul_cancel₀ _ log2_pos'.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [hc, Real.exp_log (by norm_num), Real.exp_log (by norm_num),
      show ⌊(5 : ℝ)⌋₊ = 5 by simp]
    simp only [thr 2 3 (by norm_num) (by norm_num)]
    decide
  · intro i j h
    exfalso
    have hi := i.isLt; have hj := j.isLt
    dsimp only at hi hj
    omega
  · intro i
    dsimp only
    rw [Real.log_exp, div_mul_cancel₀ _ log16_pos.ne']
  · intro i
    dsimp only
    rw [hc, Real.log_exp, Real.rpow_one]
    linarith [log5_le]

theorem BH140 : ¬ (BandHyp (Real.log 5 / Real.log 2) 1 (2 * Real.log 2 / Real.log 16) (Real.exp 16)
    (⟨1, 0, (fun _ => {3, 5}), (fun _ => Real.log 2), 0, P, W⟩ : Dirty.Data)) := by
  intro h
  have := h.2.2.1 0
  dsimp only at this
  rw [Real.log_exp, div_mul_cancel₀ _ log16_pos.ne'] at this
  linarith [log2_pos']

theorem BH141 : ¬ (BandHyp (Real.log 5 / Real.log 2) 1 0 (Real.exp 1)
    (⟨1, 0, (fun _ => {3, 5}), (fun _ => Real.log 2), 0, P, W⟩ : Dirty.Data)) := by
  intro h
  have := h.2.2.2 0
  dsimp only at this
  rw [div_mul_cancel₀ _ log2_pos'.ne', Real.log_exp, Real.rpow_one] at this
  linarith [log5_gt1]

theorem BH142 : BandHyp (Real.log ((9 : ℝ) / 2) / Real.log 2) 1 0 (Real.exp 16)
    (⟨1, 0, (fun _ => {3}), (fun _ => Real.log 2), 0, P, W⟩ : Dirty.Data) := by
  have hc : Real.log ((9 : ℝ) / 2) / Real.log 2 * Real.log 2 = Real.log (9 / 2) :=
    div_mul_cancel₀ _ log2_pos'.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [hc, Real.exp_log (by norm_num), Real.exp_log (by norm_num),
      show ⌊(9 / 2 : ℝ)⌋₊ = 4 from fl_eq _ _ (by norm_num) (by norm_num)]
    simp only [thr 2 3 (by norm_num) (by norm_num)]
    decide
  · intro i j h
    exfalso
    have hi := i.isLt; have hj := j.isLt
    dsimp only at hi hj
    omega
  · intro i
    dsimp only
    rw [zero_mul]; exact log2_pos'.le
  · intro i
    dsimp only
    rw [hc, Real.log_exp, Real.rpow_one]
    linarith [log92_le]

theorem exp_lt2 (x : ℝ) (hx : x ≤ 1 / 2) : Real.exp x < 2 := by
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.log_two_gt_d9]

theorem BH143 : BandHyp 2 1 0 (Real.exp 1)
    (⟨2, 0, (fun i => if i.val = 0 then ∅ else {2}),
      (fun i => if i.val = 0 then (1 : ℝ) / 32 else (1 : ℝ) / 2), 0, P, W⟩ : Dirty.Data) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · show (∅ : Finset ℕ) = (range (⌊Real.exp (2 * ((1 : ℝ) / 32))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp ((1 : ℝ) / 32) < (p : ℝ))
      rw [fl_eq (Real.exp (2 * ((1 : ℝ) / 32))) 1 (by norm_num [Real.one_le_exp])
        (by norm_num; exact exp_lt2 _ (by norm_num))]
      simp only [thr (Real.exp ((1 : ℝ) / 32)) 2 (by norm_num [Real.one_le_exp])
        (by norm_num; exact exp_lt2 _ (by norm_num))]
      decide
    · show ({2} : Finset ℕ) = (range (⌊Real.exp (2 * ((1 : ℝ) / 2))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp ((1 : ℝ) / 2) < (p : ℝ))
      rw [show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num,
        fl_eq (Real.exp 1) 2 (by norm_num; linarith [e_gt2]) (by norm_num; linarith [e_lt3])]
      simp only [thr (Real.exp ((1 : ℝ) / 2)) 2 (by norm_num [Real.one_le_exp])
        (by norm_num; exact exp_lt2 _ (by norm_num))]
      decide
  · intro i j h
    have hi := i.isLt; have hj := j.isLt
    dsimp only at hi hj
    have hi0 : (i : ℕ) = 0 := by omega
    have hj1 : (j : ℕ) = 1 := by omega
    show 8 * 2 * (if (i : ℕ) = 0 then (1 : ℝ) / 32 else 1 / 2) ≤ (if (j : ℕ) = 0 then (1 : ℝ) / 32 else 1 / 2)
    rw [hi0, hj1]; norm_num
  · intro i
    show (0 : ℝ) * Real.log (Real.log (Real.exp 1)) ≤ (if (i : ℕ) = 0 then (1 : ℝ) / 32 else 1 / 2)
    split_ifs <;> norm_num
  · intro i
    show (2 : ℝ) * (if (i : ℕ) = 0 then (1 : ℝ) / 32 else 1 / 2) ≤ Real.log (Real.exp 1) ^ (1 : ℝ)
    rw [Real.log_exp, Real.rpow_one]
    split_ifs <;> norm_num

theorem BH144 : ¬ (BandHyp 2 1 0 (Real.exp 1)
    (⟨2, 0, (fun i => if i.val = 0 then ∅ else {2}),
      (fun i => if i.val = 0 then (1 : ℝ) / 30 else (1 : ℝ) / 2), 0, P, W⟩ : Dirty.Data)) := by
  intro h
  have := h.2.1 ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ rfl
  change 8 * 2 * (if (0 : ℕ) = 0 then (1 : ℝ) / 30 else 1 / 2) ≤
    (if (1 : ℕ) = 0 then (1 : ℝ) / 30 else 1 / 2) at this
  norm_num at this

end

end Pins1093

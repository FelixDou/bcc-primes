import MvPlan
import Threshold667
import Scalar667

namespace SparseArith667

theorem sparse_arith : ArcsMVPlan.SparseArith := by
  intro A B t C c hA hB _ht0 ht hC hc
  let d : ℝ := max 0 (Real.log (4 * c))
  have hCp : 0 < C := by linarith
  obtain ⟨L0, hL0⟩ := eventual_budget A B t C d hA ht hCp
  refine ⟨Real.exp L0, ?_⟩
  intro x hx X P hX hXx hPl hPu
  have hxpos : 0 < x := (Real.exp_pos L0).trans_le hx
  let L : ℝ := Real.log x
  have hLlower : L0 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos L0) hx
    simpa only [Real.log_exp] using hh
  obtain ⟨hL2, hl2, hU, hSmall, hE⟩ := hL0 L hLlower
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlpos : 0 < Real.log L := by linarith
  have hPpos : 0 < P := by
    have hh := (Real.rpow_pos_of_pos hLpos C).trans_le hPl
    linarith
  have hP1 : 1 ≤ P := by
    have hh := (Real.self_le_rpow_of_one_le hL1 hC).trans hPl
    linarith
  have hqlo : C * Real.log L ≤ Real.log (2 * P) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hLpos C) hPl
    rwa [Real.log_rpow hLpos] at hh
  have hqeq : Real.log (2 * P) = Real.log 2 + Real.log P :=
    Real.log_mul (by norm_num) hPpos.ne'
  have hqu : Real.log (2 * P) ≤ L ^ t + Real.log 2 := by
    rw [hqeq]
    linarith
  let T : ℝ := 4 * (X * L ^ B)
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTlog : Real.log T ≤ L + B * Real.log L + d := by
    have hh := Real.log_le_log hX hXx
    rw [Real.log_mul hc.ne' hxpos.ne'] at hh
    have hd : Real.log (4 * c) ≤ d := le_max_right _ _
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hc.ne'] at hd
    dsimp [T]
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity),
      Real.log_mul hX.ne' (Real.rpow_pos_of_pos hLpos B).ne', Real.log_rpow hLpos]
    change Real.log X ≤ Real.log c + L at hh
    linarith
  constructor
  · intro hsmall
    have htriv : 2 * (X * L ^ B) + 2 ≤ 3 * P := by
      change 4 * (X * L ^ B) < 2 * P at hsmall
      linarith
    apply htriv.trans
    apply (Real.log_le_iff_le_exp (show 0 < 3 * P by positivity)).mp
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hPpos.ne']
    have hh : Real.log 3 + Real.log P ≤ Real.log 3 + L ^ t := by linarith
    exact hh.trans hSmall
  · intro j N _hj hpowlo hpowup hNone hN
    change (2 * P) ^ j ≤ T at hpowlo
    change T < (2 * P) ^ (j + 1) at hpowup
    change (N : ℝ) ≤ T at hN
    have hT1 : 1 ≤ T := (one_le_pow₀ (show 1 ≤ 2 * P by linarith)).trans hpowlo
    have hjq : (j : ℝ) * Real.log (2 * P) ≤ Real.log T := by
      simpa only [Real.log_pow] using Real.log_le_log (pow_pos (by positivity) j) hpowlo
    have hsq : Real.log T < ((j : ℝ) + 1) * Real.log (2 * P) := by
      simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using Real.log_lt_log hTpos hpowup
    have hjCl : (j : ℝ) * C * Real.log L ≤ 2 * L := by
      have hh := mul_le_mul_of_nonneg_left hqlo (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      nlinarith
    have hjL : (j : ℝ) ≤ L := by
      have hCl : 2 ≤ C * Real.log L := by nlinarith
      have hh := mul_le_mul_of_nonneg_left hCl (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      nlinarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNone
    have hNpos : (0 : ℝ) < N := by linarith
    have hln : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlnu : Real.log (N : ℝ) ≤ 2 * L :=
      (Real.log_le_log hNpos hN).trans (hTlog.trans hU)
    have hpre := prefactor_bound L T N hL1 hT1 hN hln hlnu
    have hTdiv : T / 2 = 2 * (X * L ^ B) := by dsimp [T]; ring
    rw [hTdiv] at hpre
    have hfrac : (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) ≤
        L ^ j * (2 * P) ^ j / P ^ (2 * j) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factorial_bound j L hjL) (by positivity)) (by positivity)
    have hprod := mul_le_mul hpre hfrac (by positivity)
      (show 0 ≤ 210 * T * L ^ 2 by positivity)
    apply hprod.trans
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [power_log L T P j hLpos hTpos hPpos,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow, Real.log_rpow hLpos]
    push_cast
    have hh := log_budget A B t C d L (L + B * Real.log L + d)
      (Real.log T) (Real.log (2 * P)) (Real.log P) j
      hA hC hl2 rfl hU hTlog hqlo hqu hqeq hjq hsq hE
    convert hh using 1 <;> ring

end SparseArith667

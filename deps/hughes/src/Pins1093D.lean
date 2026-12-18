import Pins1093C

/-! Conjuncts SN111..TI127 of `Cof2PlanPins2.PlanDefsPins` (n99), for every fixture `P`, `W`. -/

namespace Pins1093

open Cof2Plan Finset

theorem Fb0 (P : Count.PositionSet 0) (W : Count.CompanionChoice P) (ξ γ : ℕ → ℂ) (N : ℕ) :
    TypeI.Fb (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (EngineEnd.sig ξ) γ N = γ N := by
  simp [TypeI.Fb, TypeI.av, EngineEnd.sig]

theorem fl920 (a : ℝ) (k : ℕ) (ha : 0 ≤ a) (h1 : (k : ℝ) ^ 20 ≤ a ^ 9) (h2 : a ^ 9 < ((k : ℝ) + 1) ^ 20) :
    ⌊a ^ (9 / 20 : ℝ)⌋₊ = k := by
  have ht : (a ^ (9 / 20 : ℝ)) ^ (20 : ℕ) = a ^ 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have h0 : 0 ≤ a ^ (9 / 20 : ℝ) := Real.rpow_nonneg ha _
  apply fl_eq
  · by_contra hc; push_neg at hc
    have := pow_lt_pow_left₀ hc h0 (by norm_num : (20 : ℕ) ≠ 0)
    rw [ht] at this; linarith
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by positivity) hc 20
    rw [ht] at this; linarith

section
variable (P : Count.PositionSet 0) (W : Count.CompanionChoice P)

theorem SN111 : Sn (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (0 : ℝ) (fun n => (n : ℝ)) = (0 : ℂ) := by
  simp [Sn]
theorem SN112 : Sn (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (1/2 : ℝ) (fun n => (n : ℝ)) = (1 : ℂ) := by
  rw [Sn, fl_eq (1/2 : ℝ) 0 (by norm_num) (by norm_num), fl_eq (2 * (1/2) : ℝ) 1 (by norm_num) (by norm_num),
    show Finset.Ioc 0 1 = {1} from by decide]
  simp [Fb0]
theorem SN113 : Sn (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (1 : ℝ) (fun n => (n : ℝ)) = (2 : ℂ) := by
  rw [Sn, fl_eq (1 : ℝ) 1 (by norm_num) (by norm_num), fl_eq (2 * 1 : ℝ) 2 (by norm_num) (by norm_num),
    show Finset.Ioc 1 2 = {2} from by decide]
  simp [Fb0]
theorem SN114 : Sn (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (3/2 : ℝ) (fun n => (n : ℝ)) = (5 : ℂ) := by
  rw [Sn, fl_eq (3/2 : ℝ) 1 (by norm_num) (by norm_num), fl_eq (2 * (3/2) : ℝ) 3 (by norm_num) (by norm_num),
    show Finset.Ioc 1 3 = {2, 3} from by decide]
  simp [Fb0]; norm_num
theorem SN115 : Sn (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (5/4 : ℝ) (fun n => (n : ℝ)) = (2 : ℂ) := by
  rw [Sn, fl_eq (5/4 : ℝ) 1 (by norm_num) (by norm_num), fl_eq (2 * (5/4) : ℝ) 2 (by norm_num) (by norm_num),
    show Finset.Ioc 1 2 = {2} from by decide]
  simp [Fb0]
theorem SN116 : Sn (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (4 : ℝ) (fun n => (n : ℝ)) = (26 : ℂ) := by
  rw [Sn, fl_eq (4 : ℝ) 4 (by norm_num) (by norm_num), fl_eq (2 * 4 : ℝ) 8 (by norm_num) (by norm_num),
    show Finset.Ioc 4 8 = {5, 6, 7, 8} from by decide]
  simp [Fb0, Finset.sum_insert]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)
theorem SN117 : Sn (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1)
    (fun n => if n = 0 then 1 else 0) 1 (-9) (4 : ℝ) (fun _ => 1) = (4 : ℂ) := by
  rw [Sn, fl_eq (4 : ℝ) 4 (by norm_num) (by norm_num), fl_eq (2 * 4 : ℝ) 8 (by norm_num) (by norm_num),
    show Finset.Ioc 4 8 = {5, 6, 7, 8} from by decide]
  simp [Fb0, Finset.sum_insert]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)
theorem SN118 : Sn (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1)
    (fun n => (n : ℂ) + 1) 2 (-3) (3/2 : ℝ) (fun n => (n : ℝ)) = (16 : ℂ) := by
  rw [Sn, fl_eq (3/2 : ℝ) 1 (by norm_num) (by norm_num), fl_eq (2 * (3/2) : ℝ) 3 (by norm_num) (by norm_num),
    show Finset.Ioc 1 3 = {2, 3} from by decide]
  simp [Fb0]; norm_num

theorem TI119 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (2 : ℂ) := by
  rw [TI, fl920 4 1 (by norm_num) (by norm_num) (by norm_num), fl_eq (4 : ℝ) 4 (by norm_num) (by norm_num),
    fl_eq (2 * 4 : ℝ) 8 (by norm_num) (by norm_num), show Finset.Icc 1 1 = {1} from by decide,
    show Finset.Ioc 4 8 = {5, 6, 7, 8} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)
theorem TI120 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (4 : ℝ) (fun n => (n : ℝ)) (fun y => if y = 1 then 1 else 0) = (12 : ℂ) := by
  rw [TI, fl920 4 1 (by norm_num) (by norm_num) (by norm_num), fl_eq (4 : ℝ) 4 (by norm_num) (by norm_num),
    fl_eq (2 * 4 : ℝ) 8 (by norm_num) (by norm_num), show Finset.Icc 1 1 = {1} from by decide,
    show Finset.Ioc 4 8 = {5, 6, 7, 8} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)
theorem TI121 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (9 : ℝ) (fun _ => 1) (fun y => if y = 3 then 1 else 0) = (0 : ℂ) := by
  rw [TI, fl920 9 2 (by norm_num) (by norm_num) (by norm_num), show Finset.Icc 1 2 = {1, 2} from by decide]
  simp
theorem x229 : ((3 : ℝ) ^ (20 / 9 : ℝ)) ^ (9 : ℕ) = 3 ^ 20 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
theorem x229_lo : (11 : ℝ) ≤ (3 : ℝ) ^ (20 / 9 : ℝ) := by
  by_contra hc; push_neg at hc
  have := pow_lt_pow_left₀ hc (Real.rpow_nonneg (by norm_num) _) (by norm_num : (9 : ℕ) ≠ 0)
  rw [x229] at this; norm_num at this
theorem x229_hi : (3 : ℝ) ^ (20 / 9 : ℝ) < 23 / 2 := by
  by_contra hc; push_neg at hc
  have := pow_le_pow_left₀ (by norm_num) hc 9
  rw [x229] at this; norm_num at this
theorem TI122 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    ((3 : ℝ) ^ (20 / 9 : ℝ)) (fun _ => 1) (fun y => if y = 3 then 1 else 0) = (2 : ℂ) := by
  have hq : ((3 : ℝ) ^ (20 / 9 : ℝ)) ^ (9 / 20 : ℝ) = 3 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hlo := x229_lo
  have hhi := x229_hi
  rw [TI, hq, fl_eq (3 : ℝ) 3 (by norm_num) (by norm_num), fl_eq _ 11 (by norm_num; linarith) (by norm_num; linarith),
    fl_eq (2 * (3 : ℝ) ^ (20 / 9 : ℝ)) 22 (by norm_num; linarith) (by norm_num; linarith),
    show Finset.Icc 1 3 = {1, 2, 3} from by decide,
    show Finset.Ioc 11 22 = {12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)
theorem TI123 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1)
    (fun n => if n = 0 then 1 else 0) 1 (-9) (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (2 : ℂ) := by
  rw [TI, fl920 4 1 (by norm_num) (by norm_num) (by norm_num), fl_eq (4 : ℝ) 4 (by norm_num) (by norm_num),
    fl_eq (2 * 4 : ℝ) 8 (by norm_num) (by norm_num), show Finset.Icc 1 1 = {1} from by decide,
    show Finset.Ioc 4 8 = {5, 6, 7, 8} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)
theorem TI124 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1)
    (fun n => (n : ℂ) + 1) 2 (1) (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (28 : ℂ) := by
  rw [TI, fl920 4 1 (by norm_num) (by norm_num) (by norm_num), fl_eq (4 : ℝ) 4 (by norm_num) (by norm_num),
    fl_eq (2 * 4 : ℝ) 8 (by norm_num) (by norm_num), show Finset.Icc 1 1 = {1} from by decide,
    show Finset.Ioc 4 8 = {5, 6, 7, 8} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)
theorem TI125 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (0 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (0 : ℂ) := by
  rw [TI, Real.zero_rpow (by norm_num)]; simp
theorem TI126 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (5 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (2 : ℂ) := by
  rw [TI, fl920 5 2 (by norm_num) (by norm_num) (by norm_num), fl_eq (5 : ℝ) 5 (by norm_num) (by norm_num),
    fl_eq (2 * 5 : ℝ) 10 (by norm_num) (by norm_num), show Finset.Icc 1 2 = {1, 2} from by decide,
    show Finset.Ioc 5 10 = {6, 7, 8, 9, 10} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)
theorem TI127 : TI (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (5/2 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) = (2 : ℂ) := by
  rw [TI, fl920 (5/2) 1 (by norm_num) (by norm_num) (by norm_num), fl_eq (5/2 : ℝ) 2 (by norm_num) (by norm_num),
    fl_eq (2 * (5/2) : ℝ) 5 (by norm_num) (by norm_num), show Finset.Icc 1 1 = {1} from by decide,
    show Finset.Ioc 2 5 = {3, 4, 5} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Finset.sum_insert, Nat.coprime_iff_gcd_eq_one]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

end

end Pins1093

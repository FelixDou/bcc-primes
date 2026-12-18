import Pins1093G

/-! Conjuncts MT128, MT130, MT134 of `Cof2PlanPins2.PlanDefsPins` (n99). -/

namespace Pins1093

open Cof2Plan Finset

theorem fl64 : ⌊(64 : ℝ) ^ (9 / 20 : ℝ)⌋₊ = 6 := fl920 64 6 (by norm_num) (by norm_num) (by norm_num)

section
variable (P : Count.PositionSet 0) (W : Count.CompanionChoice P)

theorem MT128 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (16 : ℝ) (fun _ => 1) (fun y => if y = 3 then 1 else 0) (3 : ℝ) = (2 : ℂ) := by
  rw [MT, show ⌊(3 : ℝ)⌋₊ = 3 by simp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    prim1_sum, prim2_sum, add_zero, charsum_swap]
  simp only [prim3_val]
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl16, fl_eq (16 : ℝ) 16 (by norm_num) (by norm_num), fl_eq (2 * 16 : ℝ) 32 (by norm_num) (by norm_num),
    show Finset.Ioc 16 32 = {17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32} from by decide]
  simp only [TypeI.Vr]
  rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert,
    show Nat.totient 3 = 2 from by decide]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

theorem MT134 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 2 (1)
    (32 : ℝ) (fun _ => 1) (fun y => if y = 4 then 1 else 0) (4 : ℝ) = (0 : ℂ) := by
  rw [MT, show ⌊(4 : ℝ)⌋₊ = 4 by simp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, prim1_sum, prim2_sum, add_zero]
  have hV : ∀ N : ℕ, TypeI.Vr ⌊(32 : ℝ) ^ (9 / 20 : ℝ)⌋₊
      (fun y => (((if y = 4 then 1 else 0 : ℝ)) : ℂ)) (2 + 1) N = 0 := by
    intro N
    apply Vr_zero
    intro y hy h3
    rw [fl32] at hy
    have h1 := (mem_Icc.1 hy).1; have h2 := (mem_Icc.1 hy).2
    have : y ≠ 4 := by omega
    simp [this]
  simp only [hV, mul_zero, Finset.sum_const_zero, add_zero]
  rw [charsum_swap]
  simp only [prim4_val]
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl32, fl_eq (32 : ℝ) 32 (by norm_num) (by norm_num), fl_eq (2 * 32 : ℝ) 64 (by norm_num) (by norm_num),
    show Finset.Ioc 32 64 = {33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
      53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64} from by decide]
  simp only [TypeI.Vr]
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert,
    show Nat.totient 4 = 2 from by decide]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

set_option maxRecDepth 100000 in
theorem MT130 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (2)
    (64 : ℝ) (fun _ => 1) (fun y => if y = 5 then 1 else 0) (5 : ℝ) = (7 : ℂ) := by
  rw [MT, show ⌊(5 : ℝ)⌋₊ = 5 by simp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, prim1_sum, prim2_sum, add_zero]
  have hV3 : ∀ N : ℕ, TypeI.Vr ⌊(64 : ℝ) ^ (9 / 20 : ℝ)⌋₊
      (fun y => (((if y = 5 then 1 else 0 : ℝ)) : ℂ)) (2 + 1) N = 0 := by
    intro N
    apply Vr_zero
    intro y hy h3
    rw [fl64] at hy
    have h1 := (mem_Icc.1 hy).1; have h2 := (mem_Icc.1 hy).2
    have : y ≠ 5 := by omega
    simp [this]
  have hV4 : ∀ N : ℕ, TypeI.Vr ⌊(64 : ℝ) ^ (9 / 20 : ℝ)⌋₊
      (fun y => (((if y = 5 then 1 else 0 : ℝ)) : ℂ)) (3 + 1) N = 0 := by
    intro N
    apply Vr_zero
    intro y hy h4
    rw [fl64] at hy
    have h1 := (mem_Icc.1 hy).1; have h2 := (mem_Icc.1 hy).2
    have : y ≠ 5 := by omega
    simp [this]
  simp only [hV3, hV4, mul_zero, Finset.sum_const_zero, add_zero]
  rw [charsum_swap]
  simp only [prim5_val]
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl64, fl_eq (64 : ℝ) 64 (by norm_num) (by norm_num), fl_eq (2 * 64 : ℝ) 128 (by norm_num) (by norm_num),
    show Finset.Ioc 64 128 = {65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
      85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108,
      109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128}
      from by decide]
  simp only [TypeI.Vr]
  rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} from by decide]
  simp [Finset.sum_filter, Fb0, M0, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert,
    show Nat.totient 5 = 4 from by decide]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

end

end Pins1093

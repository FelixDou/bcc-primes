import Pins1093F

/-! Conjuncts MT129, MT131..MT133, MT135..MT138 of `Cof2PlanPins2.PlanDefsPins` (n99):
the ones whose primitive characters have modulus 1 or 2, or whose `V_r` vanishes. -/

namespace Pins1093

open Cof2Plan Finset

theorem chi2_eq_one (ψ : DirichletCharacter ℂ 2) : ψ = 1 := by
  apply MulChar.ext'
  intro a
  fin_cases a
  · show ψ 0 = (1 : DirichletCharacter ℂ 2) 0
    rw [MulChar.map_zero, MulChar.map_zero]
  · show ψ 1 = (1 : DirichletCharacter ℂ 2) 1
    rw [MulChar.map_one, MulChar.map_one]

theorem prim1_sum {_i : DecidablePred (fun ψ : DirichletCharacter ℂ (0 + 1) => ψ.IsPrimitive)}
    (f : DirichletCharacter ℂ (0 + 1) → ℂ) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (0 + 1))).filter (fun ψ => ψ.IsPrimitive), f ψ = f 1 := by
  have h : (univ : Finset (DirichletCharacter ℂ (0 + 1))).filter (fun ψ => ψ.IsPrimitive) = {1} := by
    ext ψ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; exact DirichletCharacter.level_one ψ
    · rintro rfl; exact DirichletCharacter.isPrimitive_one_level_one
  rw [h, sum_singleton]

theorem one1_apply (a : ZMod (0 + 1)) : (1 : DirichletCharacter ℂ (0 + 1)) a = 1 := by
  haveI : Subsingleton (ZMod (0 + 1)) := ZMod.subsingleton_iff.2 rfl
  exact MulChar.one_apply (isUnit_of_subsingleton a)

theorem prim2_sum {_i : DecidablePred (fun ψ : DirichletCharacter ℂ (1 + 1) => ψ.IsPrimitive)}
    (f : DirichletCharacter ℂ (1 + 1) → ℂ) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (1 + 1))).filter (fun ψ => ψ.IsPrimitive), f ψ = 0 := by
  apply Finset.sum_eq_zero
  intro ψ hψ
  exfalso
  have hp := (mem_filter.1 hψ).2
  have h1 : ψ = 1 := chi2_eq_one ψ
  rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
  norm_num at hp

theorem Vr_zero (Q : ℕ) (Wt : ℕ → ℂ) (r N : ℕ) (h : ∀ y ∈ Icc 1 Q, r ∣ y → Wt y = 0) :
    TypeI.Vr Q Wt r N = 0 := by
  unfold TypeI.Vr
  apply Finset.sum_eq_zero
  intro y hy
  obtain ⟨hy1, hy2, _⟩ := mem_filter.1 hy
  rw [h y hy1 hy2, zero_div]

theorem fl16 : ⌊(16 : ℝ) ^ (9 / 20 : ℝ)⌋₊ = 3 := fl920 16 3 (by norm_num) (by norm_num) (by norm_num)
theorem fl32 : ⌊(32 : ℝ) ^ (9 / 20 : ℝ)⌋₊ = 4 := fl920 32 4 (by norm_num) (by norm_num) (by norm_num)

section
variable (P : Count.PositionSet 0) (W : Count.CompanionChoice P)

theorem MT129 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (16 : ℝ) (fun _ => 1) (fun y => if y = 3 then 1 else 0) (5/2 : ℝ) = (5/2 : ℂ) := by
  rw [MT, fl_eq (5/2 : ℝ) 2 (by norm_num) (by norm_num), Finset.sum_range_succ, Finset.sum_range_one,
    prim1_sum, prim2_sum, add_zero]
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl16, fl_eq (16 : ℝ) 16 (by norm_num) (by norm_num), fl_eq (2 * 16 : ℝ) 32 (by norm_num) (by norm_num),
    show Finset.Ioc 16 32 = {17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32} from by decide]
  simp only [TypeI.Vr]
  rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide]
  simp [Finset.sum_filter, Fb0, M0, TypeI.Vr, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert,
    show Nat.totient 3 = 2 from by decide]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

theorem MT131 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (4 : ℝ) (fun n => (n : ℝ)) (fun y => if y = 1 then 1 else 0) (1 : ℝ) = (12 : ℂ) := by
  rw [MT, show ⌊(1 : ℝ)⌋₊ = 1 by simp, Finset.sum_range_one, prim1_sum]
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl920 4 1 (by norm_num) (by norm_num) (by norm_num), fl_eq (4 : ℝ) 4 (by norm_num) (by norm_num),
    fl_eq (2 * 4 : ℝ) 8 (by norm_num) (by norm_num), show Finset.Ioc 4 8 = {5, 6, 7, 8} from by decide]
  simp [Finset.sum_filter, Fb0, M0, TypeI.Vr, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

theorem MT132 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (0 : ℝ) = (0 : ℂ) := by
  rw [MT]; simp

theorem MT133 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (-1 : ℝ) = (0 : ℂ) := by
  rw [MT, Nat.floor_eq_zero.2 (by norm_num)]; simp

theorem MT135 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 2 (1)
    (32 : ℝ) (fun _ => 1) (fun y => if y = 4 then 1 else 0) (3 : ℝ) = (8 : ℂ) := by
  rw [MT, show ⌊(3 : ℝ)⌋₊ = 3 by simp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    prim1_sum, prim2_sum, add_zero]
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
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl32, fl_eq (32 : ℝ) 32 (by norm_num) (by norm_num), fl_eq (2 * 32 : ℝ) 64 (by norm_num) (by norm_num),
    show Finset.Ioc 32 64 = {33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
      53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64} from by decide]
  simp only [TypeI.Vr]
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide]
  simp [Finset.sum_filter, Fb0, M0, TypeI.Vr, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert,
    show Nat.totient 4 = 2 from by decide]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

theorem MT136 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun n => (n : ℂ) + 1) 2 (1)
    (4 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (1 : ℝ) = (28 : ℂ) := by
  rw [MT, show ⌊(1 : ℝ)⌋₊ = 1 by simp, Finset.sum_range_one, prim1_sum]
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl920 4 1 (by norm_num) (by norm_num) (by norm_num), fl_eq (4 : ℝ) 4 (by norm_num) (by norm_num),
    fl_eq (2 * 4 : ℝ) 8 (by norm_num) (by norm_num), show Finset.Ioc 4 8 = {5, 6, 7, 8} from by decide]
  simp [Finset.sum_filter, Fb0, M0, TypeI.Vr, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

theorem MT137 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (5 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (1 : ℝ) = (2 : ℂ) := by
  rw [MT, show ⌊(1 : ℝ)⌋₊ = 1 by simp, Finset.sum_range_one, prim1_sum]
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl920 5 2 (by norm_num) (by norm_num) (by norm_num), fl_eq (5 : ℝ) 5 (by norm_num) (by norm_num),
    fl_eq (2 * 5 : ℝ) 10 (by norm_num) (by norm_num), show Finset.Ioc 5 10 = {6, 7, 8, 9, 10} from by decide]
  simp only [TypeI.Vr]
  rw [show Finset.Icc 1 2 = {1, 2} from by decide]
  simp [Finset.sum_filter, Fb0, M0, TypeI.Vr, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

theorem MT138 : MT (⟨0, 0, Fin.elim0, Fin.elim0, 0, P, W⟩ : Dirty.Data) (fun _ => 1) (fun _ => 1) 1 (1)
    (5/2 : ℝ) (fun _ => 1) (fun y => if y = 1 then 1 else 0) (1 : ℝ) = (2 : ℂ) := by
  rw [MT, show ⌊(1 : ℝ)⌋₊ = 1 by simp, Finset.sum_range_one, prim1_sum]
  simp only [one1_apply, map_one, one_mul, mul_one]
  rw [fl920 (5/2) 1 (by norm_num) (by norm_num) (by norm_num), fl_eq (5/2 : ℝ) 2 (by norm_num) (by norm_num),
    fl_eq (2 * (5/2) : ℝ) 5 (by norm_num) (by norm_num), show Finset.Ioc 2 5 = {3, 4, 5} from by decide]
  simp [Finset.sum_filter, Fb0, M0, TypeI.Vr, Nat.coprime_iff_gcd_eq_one, Finset.sum_insert]
  all_goals (try norm_num)
  all_goals (try norm_cast)
  all_goals (try decide)

end

end Pins1093

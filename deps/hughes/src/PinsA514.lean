import RootEdgeDefs487

/-! Proof of the frozen closed pins `RootEdge487.DefsPins` (node n93, RootEdgeDefs487.lean,
sha256 61c14e72...), part A: the scalar helpers of `Fixed`, the eight signed kernel modes and the
zero guards of `modelK`, the endpoint-aware cells and the four `arithK` modes.
Proof only: every definition is imported from the frozen chain and none is restated. The
abbreviations below are local names for the literal fixtures of `DefsPins`, nothing more. -/

namespace PinsA514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

open Classical in
/-- The literal `F` of `DefsPins`. -/
noncomputable abbrev F0 : Fixed := ⟨1, 1, Nat.le_refl 1, 2, 1/100, 2/5, 1, 2, 1, 1, 1, 0, 0, fun _ => 0⟩
open Classical in
noncomputable abbrev kz : Kern := ⟨1, 0, fun _ => 0, fun _ => 0, cmpM1 1 1 1⟩
open Classical in
noncomputable abbrev kp : Kern := ⟨1, 1, fun _ => 1, fun t => if t = 1 then 1 else 0,
    fun n => ((n + 2 : ℤ) : ℂ)⟩
open Classical in
noncomputable abbrev km : Kern := {kp with ψ1 := fun t => if t = -1 then 1 else 0}
open Classical in
noncomputable abbrev ku : Kern := ⟨1, 1, fun _ => 1, fun _ => 1, fun _ => 1⟩
open Classical in
noncomputable abbrev Q1 : Cell := ⟨1,16,1,2,0,1,Set.Icc 1 16,Set.Icc 1 2,Set.Ico 0 1⟩

/-! ### Fixed, Valid and the scalar helpers -/

lemma valid_F : Valid F0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun t => by simp, fun t _ => rfl⟩

lemma not_valid_F : ¬ Valid {F0 with ν := 0} := fun h => h.1 rfl

lemma U_F : U F0 = 0 := by simp [U]
lemma U_F' : U {F0 with T0 := -1} = 0 := by norm_num [U]
lemma v_F : v F0 = 1 := by simp [v]
lemma cp_F : cp F0 = 32 := by norm_num [cp, v, U]
lemma size_kz : size F0 kz = 0 := by simp [size]
lemma size_ku : size F0 ku = 32 := by norm_num [size, cp_F]
lemma sum_F : sumConstant F0 = 0 := by simp [sumConstant, U]
lemma sum_F' : sumConstant {F0 with ψm := 1} = 64 := by norm_num [sumConstant, U]
lemma u_F : u F0 = 41/100 := by norm_num [u]
lemma alpha_val : alpha = 16/15 := rfl
lemma CT_F : CT F0 = Real.log 32 + 31/15 := by
  rw [CT, cp_F, alpha]; norm_num; ring
lemma W_F : W F0 = 1 := by norm_num [W]
lemma CM_F : CM F0 = 22/3 + 2 * Real.log 3 + 2 * Real.log 32 := by
  rw [CM, CT_F, W_F, alpha]; simp; ring

lemma e_pos : 0 < Real.exp 1 := Real.exp_pos 1

lemma D1_F : D1 F0 = Real.log 2 + 1 / (41 * Real.exp 1) + 22/15 := by
  rw [D1, u_F, alpha]
  have := e_pos
  simp only [Nat.cast_one, one_mul]
  field_simp
  ring

lemma D2_F : D2 F0 = 3 * Real.log 2 + 2 / (41 * Real.exp 1) + 64/15 := by
  rw [D2, u_F, alpha]
  have := e_pos
  simp only [Nat.cast_one, mul_one]
  field_simp
  ring

lemma D1_le_D2 : D1 F0 ≤ D2 F0 := by
  rw [D1_F, D2_F]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he : 0 ≤ 1 / (41 * Real.exp 1) := by have := e_pos; positivity
  have : 2 / (41 * Real.exp 1) = 2 * (1 / (41 * Real.exp 1)) := by ring
  rw [this]
  linarith

lemma CN_F : CN F0 = Real.log 10 + 3 * Real.log 2 + 2 / (41 * Real.exp 1) + 64/15 := by
  rw [CN, max_eq_right D1_le_D2, D2_F, v_F]
  norm_num
  ring

lemma CT_le_CN : CT F0 ≤ CN F0 := by
  rw [CT_F, CN_F]
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h4 : 2 * Real.log 2 ≤ Real.log 10 := by
    rw [← Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    exact Real.log_le_log (by positivity) (by norm_num)
  have he : 0 ≤ 2 / (41 * Real.exp 1) := by have := e_pos; positivity
  linarith

lemma CB_F : CB F0 = Real.log 20510 + Real.log 10 + 3 * Real.log 2 +
    2 / (41 * Real.exp 1) + 64/15 := by
  rw [CB, max_eq_right CT_le_CN, CN_F, v_F]
  norm_num
  ring

lemma D1_F0 : D1 {F0 with κ := 0, θ := 0} = Real.log 2 + 22/15 := by
  norm_num [D1, u, alpha]; ring
lemma D2_F0 : D2 {F0 with κ := 0, θ := 0} = 3 * Real.log 2 + 64/15 := by
  norm_num [D2, u, alpha]

/-! ### The eight signed kernel modes and the zero guards of `modelK` -/

lemma mk_kp_ff : modelK kp false false e1 (1,1) 1 2 3 = 1 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]
lemma mk_kp_ft : modelK kp false true e1 (1,1) 1 2 3 = 0 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]
lemma mk_kp_tf : modelK kp true false e1 (1,1) 1 2 3 = 2 := by
  norm_num [modelK, PsiComp, env, Count.det, e1]
lemma mk_kp_tt : modelK kp true true e1 (1,1) 1 2 3 = 0 := by
  norm_num [modelK, PsiComp, env, Count.det, e1]
lemma mk_km_ff : modelK km false false e1 (1,1) 1 2 3 = 0 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]
lemma mk_km_ft : modelK km false true e1 (1,1) 1 2 3 = 1 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]
lemma mk_km_tf : modelK km true false e1 (1,1) 1 2 3 = 0 := by
  norm_num [modelK, PsiComp, env, Count.det, e1]
lemma mk_km_tt : modelK km true true e1 (1,1) 1 2 3 = 2 := by
  norm_num [modelK, PsiComp, env, Count.det, e1]

lemma mk_zero : ∀ comp rev : Bool, modelK kp comp rev e1 (1,1) 0 2 3 = 0 ∧
    modelK ku comp rev e1 e1 0 1 1 = 0 ∧
    modelK {kp with Y := 0} comp rev e1 (1,1) 1 2 3 = 0 ∧
    modelK {kp with d0 := 0} comp rev e1 (1,1) 1 2 3 = 0 := by
  intro comp rev
  cases comp <;> cases rev <;> norm_num [modelK, PsiRaw, PsiComp, env, Count.det, e1]

lemma mk_kuY : modelK {ku with Y := 0} false false e1 (1,1) 1 2 3 = 1 := by
  norm_num [modelK, PsiRaw, env, Count.det, e1]

/-! ### Endpoint-aware cells -/

lemma Q_set : Q1.set = rootBox := rfl
lemma Q_vol : Q1.vol = 15 := by norm_num [Cell.vol]
lemma Q_valid : Q1.valid :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Set.Ioo_subset_Icc_self, subset_rfl,
    Set.Ioo_subset_Icc_self, subset_rfl, Set.Ioo_subset_Ico_self, Set.Ico_subset_Icc_self,
    subset_rfl, measurableSet_Icc, measurableSet_Icc, measurableSet_Ico⟩
lemma cellUnion_Q : cellUnion {Q1} = rootBox := by
  ext q; simp [cellUnion, Cell.set, rootBox]
lemma cellUnion_empty : cellUnion ∅ = ∅ := by
  ext q; simp [cellUnion]

lemma Q0_pins : (let Q0 : Cell := ⟨1,1,1,1,0,0,{1},{1},{0}⟩
    Q0.set = {(1,1,0)} ∧ Q0.vol = 0 ∧ Q0.valid) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Cell.set]
  · simp [Cell.vol]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, measurableSet_singleton _, measurableSet_singleton _,
      measurableSet_singleton _⟩

lemma Q_not_valid : ¬ Cell.valid {Q1 with I3 := Set.Icc 0 1} := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := h
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have h2 := h16 h1
  simp at h2

/-! ### The four modes of `arithK` -/

lemma arithK_modes : ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (s t : AState X A B),
    arithK X k L A0 ν A B false false s t = kNuRaw X k ν A B s t ∧
    arithK X k L A0 ν A B false true s t = kNuRaw X k ν A B t s ∧
    arithK X k L A0 ν A B true false s t = kNuComp X k L A0 ν A B s t ∧
    arithK X k L A0 ν A B true true s t = kNuComp X k L A0 ν A B t s :=
  fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

end PinsA514

import H613Data
import H613Risk
namespace HeadV613
open Finset
noncomputable def vl (t : ℕ) : ℝ := ((t^2 : ℕ) : ℝ)^10
def ve (t : ℕ) (i : Fin 21) : ℕ := (t^2+22)*16^i.val
noncomputable def vw (t : ℕ) (i : Fin 21) : ℝ := (ve t i : ℝ)*Real.log 2
def vn (t : ℕ) (i : Fin 21) : ℕ := 2^(ve t i)
lemma exp_vw (t : ℕ) (i : Fin 21) : Real.exp (vw t i) = (vn t i : ℝ) := by
  rw [vw,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  simp [vn]
lemma vn_two (t : ℕ) (i : Fin 21) : 2 ≤ vn t i := by
  have he : 1 ≤ ve t i := by
    dsimp [ve]
    have hp : 1 ≤ (16 : ℕ)^i.val := Nat.one_le_pow _ _ (by decide)
    nlinarith
  exact (show 2^1 ≤ 2^(ve t i) from Nat.pow_le_pow_right (by decide) he)
lemma chain_room (t : ℕ) (i : Fin 21) :
    (2^(t^2+22)*vn t i : ℕ) ≤ (vn t i)^2 := by
  have hp : 1 ≤ (16 : ℕ)^i.val := Nat.one_le_pow _ _ (by decide)
  have he : t^2+22 ≤ ve t i := by dsimp [ve]; nlinarith
  have hb : 2^(t^2+22) ≤ vn t i := Nat.pow_le_pow_right (by decide) he
  simpa [pow_two] using Nat.mul_le_mul_right (vn t i) hb
lemma vw_nonneg (t : ℕ) (i : Fin 21) : 0 ≤ vw t i := by
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
lemma vw_spacing (t : ℕ) (i j : Fin 21) (hij : i.val+1=j.val) : 8*2*vw t i ≤ vw t j := by
  apply le_of_eq
  dsimp [vw,ve]
  rw [← hij,pow_succ]
  push_cast
  ring
lemma vl_root (t : ℕ) : vl t ^ (1/10 : ℝ) = (t^2 : ℕ) := scale_root _ (Nat.cast_nonneg _)
lemma vl_cube (t : ℕ) : vl t ^ (3/10 : ℝ) = ((t^2 : ℕ) : ℝ)^3 := scale_cube _ (Nat.cast_nonneg _)
lemma scale_bounds (t : ℕ) (ht : 10^30 ≤ t) :
    2 ≤ vl t ∧ (t : ℝ) ≤ vl t ∧
    (∀ i, 600*Real.log (vl t) ≤ vw t i) ∧
    (∀ i, 2*vw t i ≤ vl t^(3/10 : ℝ)) ∧
    2*(∑ i, vw t i) ≤ vl t^(3/10 : ℝ) ∧
    vw t 0 ≤ vl t^(1/10 : ℝ) ∧
    2*((t^2 : ℕ)+3 : ℝ)*(∑ i, vw t i)+2*Real.log 2 ≤ vl t := by
  let M : ℝ := (t^2 : ℕ)
  let C : ℝ := 42*16^20
  have htr : (10^30 : ℝ) ≤ t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by norm_num at htr ⊢; linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hM : M = (t : ℝ)^2 := by simp [M]
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hMbig : 4*C+100000 ≤ M := by
    rw [hM]
    norm_num [C]
    nlinarith only [htr, ht1]
  have hM2 : 22 ≤ M := by norm_num [C] at hMbig; linarith
  have hl2 : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2' : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 ≤ Real.log 2 := by linarith
  have hMpower : M^3 ≤ M^10 := pow_le_pow_right₀ hM1 (by decide)
  have hMpower1 : M ≤ M^10 := le_self_pow₀ hM1 (by decide)
  have hwid (i : Fin 21) : vw t i = (M+22)*(16 : ℝ)^i.val*Real.log 2 := by
    simp [vw,ve,M]
  have hwlo (i : Fin 21) : (M+22)*Real.log 2 ≤ vw t i := by
    rw [hwid]
    have hp : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ M+22 by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hmul hl20]
  have hwup (i : Fin 21) : vw t i ≤ 2*M*16^20 := by
    rw [hwid]
    have hp : (16 : ℝ)^i.val ≤ 16^20 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp0 : (0 : ℝ) ≤ 16^i.val := by positivity
    calc
      _ ≤ (M+22)*16^i.val := by nlinarith [mul_nonneg (show 0 ≤ M+22 by linarith) hp0]
      _ ≤ 2*M*16^i.val := by nlinarith
      _ ≤ 2*M*16^20 := mul_le_mul_of_nonneg_left hp (by linarith)
  have hsum : (∑ i, vw t i) ≤ C*M := by
    calc
      _ ≤ ∑ _i : Fin 21, 2*M*16^20 := Finset.sum_le_sum (fun i _ => hwup i)
      _ = C*M := by simp [C]; ring
  have hsum0 : 0 ≤ ∑ i, vw t i := Finset.sum_nonneg (fun i _ => vw_nonneg t i)
  have hMc : 2*C ≤ M := by norm_num [C] at hMbig ⊢; linarith
  have hM_sq : M ≤ M^2 := le_self_pow₀ hM1 (by decide)
  have hcubic : 2*C*M ≤ M^3 := by
    have h := mul_le_mul_of_nonneg_right hMc (show 0 ≤ M by linarith)
    have hp : M^2 ≤ M^3 := pow_le_pow_right₀ hM1 (by decide)
    nlinarith
  have hlog : Real.log (vl t) = 20*Real.log t := by
    dsimp [vl]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    norm_num
    ring
  have hlogt : Real.log (t : ℝ) ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
  have hlow : 600*Real.log (vl t) ≤ (M+22)*Real.log 2 := by
    rw [hlog]
    have hl := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ M+22 by linarith)
    rw [hM] at hl
    have ht18000 : (18000 : ℝ) ≤ t := by linarith
    nlinarith
  refine ⟨?_, ?_, fun i => hlow.trans (hwlo i), ?_, ?_, ?_, ?_⟩
  · change 2 ≤ M^10
    linarith
  · change (t : ℝ) ≤ M^10
    have htm : (t : ℝ) ≤ M := by rw [hM]; nlinarith
    exact htm.trans hMpower1
  · intro i
    rw [vl_cube]
    have hi : vw t i ≤ ∑ j, vw t j :=
      Finset.single_le_sum (fun j _ => vw_nonneg t j) (Finset.mem_univ i)
    have hh := mul_le_mul_of_nonneg_left (hi.trans hsum) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [hcubic]
  · rw [vl_cube]
    have hh := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [hcubic]
  · rw [vl_root, hwid]
    norm_num only [Fin.val_zero, pow_zero, mul_one]
    change (M+22)*Real.log 2 ≤ M
    nlinarith [mul_le_mul_of_nonneg_left hl2' (show 0 ≤ M+22 by linarith)]
  · change 2*(M+3)*(∑ i, vw t i)+2*Real.log 2 ≤ M^10
    have hup : 2*(M+3)*(∑ i, vw t i) ≤ 4*C*M^2 := by
      have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*(M+3) by linarith)
      have hC : 0 ≤ C := by norm_num [C]
      nlinarith [mul_nonneg hC (show 0 ≤ M*(M-3) by apply mul_nonneg <;> linarith)]
    have hpoly : 4*C*M^2+2 ≤ M^3 := by
      have h1 : 4*C+2 ≤ M := by linarith
      have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg M)
      nlinarith
    linarith
end HeadV613

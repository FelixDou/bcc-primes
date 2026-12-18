import ArcsFoldTargets
import NVB783Band
-- unit: NVB783Scale.lean (sha256 83c9c9cfac2f526a...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace NVBFold811 (was NVB783); proofs unchanged apart from names.

/-!
# NonVacB (ArcRed), module 2: the bands, the scales and the cutoff.

Adapted in the fresh namespace `NVBFold811` from the audited H613Data, H613Risk, H613OldScale, H613Bump and
H613Bands of Headline. The data at parameter `t`: `K = 21`, `J = t^2`, `w_i = (t^2+22) 16^i log 2`,
the exact bands of `ArcsFold.Engine.BHyp` at `c = 2`, `L = (t^2)^10`. New here: the lower band condition
`C_♭ log L ≤ w_i` for every `C_♭ ≥ 0` once `30 C_♭ ≤ t` (H613 had only `C_♭ = 600`), and the
properties of the frozen `ArcsFold.ArcsMJ.etaNV`.
-/

namespace NVBFold811

open Reg ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot NVB783 ArcsFold.EngineEnd

/-- One admissible position and its determinant-one companion. -/
def pos1 : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]

/-- The companion `(0,1)` of `e_1`. -/
def comp1 : Count.CompanionChoice pos1 where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det, Count.e1]

lemma root10 (M : ℝ) (hM : 0 ≤ M) : (M ^ (10 : ℕ)) ^ (1/10 : ℝ) = M := by
  simpa using Real.pow_rpow_inv_natCast hM (show (10 : ℕ) ≠ 0 by norm_num)

lemma cube10 (M : ℝ) (hM : 0 ≤ M) : (M ^ (10 : ℕ)) ^ (3/10 : ℝ) = M^3 := by
  rw [← Real.rpow_natCast_mul hM]
  norm_num

/-- `L = (t^2)^10`. -/
noncomputable def vl (t : ℕ) : ℝ := ((t^2 : ℕ) : ℝ)^10
/-- `w_i / log 2`. -/
def ve (t : ℕ) (i : Fin 21) : ℕ := (t^2+22)*16^i.val
/-- `w_i = (t^2+22) 16^i log 2`. -/
noncomputable def vw (t : ℕ) (i : Fin 21) : ℝ := (ve t i : ℝ)*Real.log 2
/-- `e^{w_i} = 2^{(t^2+22) 16^i}`. -/
def vn (t : ℕ) (i : Fin 21) : ℕ := 2^(ve t i)

/-- The data at parameter `t`. -/
noncomputable def data (t : ℕ) : Dirty.Data where
  K := 21
  J := t^2
  band := fun i => bandSet 2 (vw t i)
  w := vw t
  ρ := 0
  Zz := pos1
  W := comp1

lemma exp_vw (t : ℕ) (i : Fin 21) : Real.exp (vw t i) = (vn t i : ℝ) := by
  rw [vw,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  simp [vn]

lemma vw_nonneg (t : ℕ) (i : Fin 21) : 0 ≤ vw t i := by
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))

lemma vw_spacing (t : ℕ) (i j : Fin 21) (hij : i.val+1=j.val) : 8*2*vw t i ≤ vw t j := by
  apply le_of_eq
  dsimp [vw,ve]
  rw [← hij,pow_succ]
  push_cast
  ring

lemma vl_root (t : ℕ) : vl t ^ (1/10 : ℝ) = (t^2 : ℕ) := root10 _ (Nat.cast_nonneg _)
lemma vl_cube (t : ℕ) : vl t ^ (3/10 : ℝ) = ((t^2 : ℕ) : ℝ)^3 := cube10 _ (Nat.cast_nonneg _)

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

/-- New: the lower band condition `C_♭ log L ≤ w_i` for every `C_♭ ≥ 0`, once `30 C_♭ ≤ t`. -/
lemma cflat_lower (t : ℕ) (Cflat : ℝ) (hC : 0 ≤ Cflat) (ht : 1 ≤ t) (htC : 30*Cflat ≤ t)
    (i : Fin 21) : Cflat*Real.log (vl t) ≤ vw t i := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : Real.log (vl t) = 20*Real.log t := by
    dsimp [vl]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    norm_num
    ring
  have hlogt : Real.log (t : ℝ) ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
  have hlogt0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have hl2 : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
  have hw : ((t : ℝ)^2)*(2/3) ≤ vw t i := by
    have heN : t^2 ≤ ve t i :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by positivity))
    have he : (t : ℝ)^2 ≤ (ve t i : ℝ) := by exact_mod_cast heN
    have h0 : (0 : ℝ) ≤ (t : ℝ)^2 := sq_nonneg _
    calc ((t : ℝ)^2)*(2/3) ≤ (ve t i : ℝ)*(2/3) := by nlinarith
      _ ≤ (ve t i : ℝ)*Real.log 2 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = vw t i := rfl
  rw [hlog]
  have h1 : Cflat*(20*Real.log t) ≤ Cflat*(20*t) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have h2 : Cflat*(20*(t : ℝ)) ≤ (t : ℝ)^2*(2/3) := by nlinarith
  linarith

/-- The band upper end: every prime of `P_i` is at most `e^{2 w_i}`. -/
lemma data_band_upper (t : ℕ) (i : Fin (data t).K) (p : ℕ) (hp : p ∈ P (data t) i) :
    (p : ℝ) ≤ Real.exp (2*(data t).w i) := by
  have hb := (Finset.mem_filter.mp hp).1
  change p ∈ bandSet 2 (vw t i) at hb
  have hr := (Finset.mem_filter.mp hb).1
  have hn : p ≤ ⌊Real.exp (2*vw t i)⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hn

lemma data_band_lower (t : ℕ) (i : Fin (data t).K) (p : ℕ) (hp : p ∈ P (data t) i) :
    Real.exp (vw t i) < (p : ℝ) := by
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2

lemma data_prime (t : ℕ) (i : Fin (data t).K) (p : ℕ) (hp : p ∈ P (data t) i) : p.Prime :=
  (Finset.mem_filter.mp hp).2

lemma vw_lower (t : ℕ) (ht : 2 ≤ t) (i : Fin 21) : 16 ≤ vw t i := by
  have hl2 : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have heN : 24 ≤ ve t i := by
    have h1 : t^2+22 ≤ ve t i := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : 4 ≤ t^2 := by nlinarith
    linarith
  have he : (24 : ℝ) ≤ (ve t i : ℝ) := by exact_mod_cast heN
  calc (16 : ℝ) = 24*(2/3) := by norm_num
    _ ≤ (ve t i : ℝ)*Real.log 2 := mul_le_mul he hl2 (by norm_num) (Nat.cast_nonneg _)
    _ = vw t i := rfl

/-- `1/32 ≤ V_i` (the explicit band bound of module 1). -/
lemma data_vb (t : ℕ) (ht : 2 ≤ t) (i : Fin (data t).K) :
    (1 : ℝ)/32 ≤ Vb (data t) i := by
  have hp : P (data t) i = bandSet 2 (vw t i) := by
    ext p
    simp [P,data,bandSet,and_assoc]
    tauto
  rw [Vb,hp]
  exact v1_explicit 2 (by norm_num) (vw t i) (vw_lower t ht i)

lemma vw_order (t : ℕ) (i j : Fin 21) (hij : i < j) : 2*vw t i ≤ vw t j := by
  have hp : (16 : ℕ)^(i.val+1) ≤ 16^j.val := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2*ve t i ≤ ve t j := by
    dsimp [ve]
    have hm := Nat.mul_le_mul_left (t^2+22) hp
    rw [pow_succ (16 : ℕ) i.val] at hm
    calc
      2*((t^2+22)*16^i.val) ≤ 16*((t^2+22)*16^i.val) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)
      _ = (t^2+22)*(16^i.val*16) := by ring
      _ ≤ (t^2+22)*16^j.val := hm
  have her : (2 : ℝ)*(ve t i : ℝ) ≤ ve t j := by exact_mod_cast he
  have hm := mul_le_mul_of_nonneg_right her (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  simpa only [vw,mul_assoc] using hm

/-- The bands are disjoint. -/
lemma data_distinct (t : ℕ) (i j : Fin (data t).K) (hij : i ≠ j)
    (p q : ℕ) (hp : p ∈ P (data t) i) (hq : q ∈ P (data t) j) : p ≠ q := by
  intro he
  subst q
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := data_band_upper t i p hp
    have h2 := data_band_lower t j p hq
    have h3 := Real.exp_le_exp.mpr (vw_order t i j hlt)
    exact (not_lt_of_ge (h1.trans h3)) h2
  · have h1 := data_band_upper t j p hq
    have h2 := data_band_lower t i p hp
    have h3 := Real.exp_le_exp.mpr (vw_order t j i hgt)
    exact (not_lt_of_ge (h1.trans h3)) h2

/-- The frozen `etaNV` as a bump. -/
noncomputable def etaB : ContDiffBump (5/2 : ℝ) := ⟨1, 3/2, by norm_num, by norm_num⟩

lemma etaNV_eq : ArcsFold.ArcsMJ.etaNV = ⇑etaB := rfl

lemma eta_bound (x : ℝ) : |ArcsFold.ArcsMJ.etaNV x| ≤ 1 := by
  rw [etaNV_eq, abs_of_nonneg etaB.nonneg]
  exact etaB.le_one

lemma eta_zero (x : ℝ) (hx : x < 1 ∨ 4 < x) : ArcsFold.ArcsMJ.etaNV x = 0 := by
  rw [etaNV_eq]
  apply etaB.zero_of_le_dist
  change (3/2 : ℝ) ≤ |x-5/2|
  rw [le_abs]
  rcases hx with h | h
  · right; linarith
  · left; linarith

lemma eta_pos (x : ℝ) (h1 : 1 < x) (h4 : x < 4) : 0 < ArcsFold.ArcsMJ.etaNV x := by
  rw [etaNV_eq]
  apply etaB.pos_of_mem_ball
  change |x-5/2| < (3/2 : ℝ)
  rw [abs_lt]
  constructor <;> linarith

end NVBFold811

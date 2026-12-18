import T4nvMain
import BoxB2

/-!
`BoxB2.B2NonVac` (n26), witnessed by Dirty n34's data, reused unchanged from its
proof files `T4nvCmp/T4nvData/T4nvGood/T4nvEntry/T4nvMain.lean` (they give the data `X0, k0`, Good at both
states, `BandHyp`, `V_i`, the `Ψ^comp` bounds with `Cc = Ct = 4`, and the quadruples `qbS, qbT`).
The one new fact: `cmpM1 1 1 128 0 = vol(M1) ≠ 0`, since `M1 1 1 128 ⊇ [0, 1/64]`. Hence the comparison
kernel at `(stS, stT)` is `(128/223) cmpM1(0) ≠ 0` (`det(zu, e1)/223 - 227 + 211 = 0`), the entry of
`M^{St,I}` with `St = I = {0}` at `(qbS, qbT)` is nonzero, and the weighted column sum at `qbT` and the
weighted row sum at `qbS` are positive.
-/

namespace Dirty
namespace T4nv
namespace B2nv

open Reg Count MeasureTheory

theorem M1_sup : Set.Icc (0 : ℝ) (1 / 64) ⊆ M1 1 1 128 := by
  rintro θ ⟨h0, h1⟩
  refine ⟨h0, by linarith, 1, 0, le_refl _, by rw [Real.one_rpow]; norm_num, by decide, ?_⟩
  rw [Real.one_rpow]
  have hr : round θ = 0 := by
    rw [round_eq_zero_iff]
    constructor <;> linarith
  unfold dZ
  simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero, hr, abs_of_nonneg h0]
  linarith

theorem vol_pos : 0 < volume.real (M1 1 1 128) := by
  rw [measureReal_def]
  apply ENNReal.toReal_pos
  · intro h0
    have hm := measure_mono (μ := volume) M1_sup
    rw [h0, Real.volume_Icc] at hm
    norm_num at hm
  · exact (lt_of_le_of_lt vol_M1 ENNReal.ofReal_lt_top).ne

theorem cmp0_ne : cmpM1 1 1 128 0 ≠ 0 := by
  unfold cmpM1
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero]
  rw [MeasureTheory.setIntegral_const]
  intro h
  rw [smul_eq_zero] at h
  rcases h with h | h
  · exact vol_pos.ne' h
  · exact one_ne_zero h

theorem kComp_ST : kComp X0 k0 stS stT ≠ 0 := by
  show PsiComp k0 zu e1 (Dprod X0 stS stT) (aprod X0 stS stT) (bprod X0 stS stT) ≠ 0
  rw [Dprod_ST, aprod_ST, bprod_ST]
  unfold PsiComp
  rw [env_ST, det_zu_e1]
  have h0 : (3568 : ℤ) / ((223 : ℕ) : ℤ) - ((227 : ℕ) : ℤ) + ((211 : ℕ) : ℤ) = 0 := by norm_num
  rw [h0, cmp_k0]
  exact mul_ne_zero (by norm_num) cmp0_ne

theorem AAAc_ST : AAAof (setup X0) (Good X0 k0) (kComp X0 k0) stS stT ≠ 0 := by
  unfold AAAof
  rw [if_pos ⟨joined_ST, good_S, good_T⟩]
  exact mul_ne_zero coef_ne kComp_ST

theorem entryc_ne :
    MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kComp X0 k0)) {i0} {i0} 1 qbS qbT ≠ 0 := by
  show MSI (setup X0) (AAAof (setup X0) (Good X0 k0) (kComp X0 k0)) {i0} {i0} qS qT ≠ 0
  unfold MSI
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero AAAc_ST ?_) ?_) ?_
  · refine ne_of_eq_of_ne (Finset.prod_eq_one ?_) one_ne_zero
    intro p hp
    change p ∈ (grp stS ∪ grp stT)ᶜ at hp
    rw [Finset.mem_compl, Finset.mem_union, memGs, memGt] at hp
    push_neg at hp
    change (if fS p = fT p then (1:ℂ) else 0) = 1
    rw [fS_of_ne hp.2.1, fT_of_ne hp.1.2, if_pos rfl]
  · refine ne_of_eq_of_ne (Finset.prod_eq_one ?_) one_ne_zero
    intro p hp
    change p ∈ grp stS \ grp stT at hp
    rw [sdiff_ST, Finset.mem_singleton] at hp
    subst hp
    have hb : (setup X0).band s227 ∈ ({i0} : Finset (Fin (setup X0).K)) :=
      Finset.mem_singleton.2 (fin_eq' _ _)
    change (if (setup X0).band s227 ∈ ({i0} : Finset (Fin (setup X0).K)) then
      (if fT s227 = some ((setup X0).line posU s227) then (1:ℂ) else 0)
      else (if fT s227 = none then ov (setup X0) s227 else 0)) = 1
    rw [if_pos hb, if_pos]
    simp [fT]
  · refine ne_of_eq_of_ne (Finset.prod_eq_one ?_) one_ne_zero
    intro p hp
    change p ∈ grp stT \ grp stS at hp
    rw [sdiff_TS, Finset.mem_singleton] at hp
    subst hp
    have hb : (setup X0).band s211 ∈ ({i0} : Finset (Fin (setup X0).K)) :=
      Finset.mem_singleton.2 (fin_eq' _ _)
    change (if (setup X0).band s211 ∈ ({i0} : Finset (Fin (setup X0).K)) then
      (if fS s211 = some ((setup X0).line posE s211) then (1:ℂ) else 0)
      else (if fS s211 = none then ov (setup X0) s211 else 0)) = 1
    rw [if_pos hb, if_pos]
    simp [fS]

theorem gw_pos' {D : Setup} (q : Quad D) : 0 < gw D q := by
  unfold gw
  apply Finset.prod_pos
  intro p _
  apply inv_pos.2
  apply Real.sqrt_pos.2
  exact_mod_cast Fintype.card_pos

/-- A nonzero entry `M(s,t)` makes the weighted column sum at `t` positive (any `Setup`). -/
theorem colW_pos {D : Setup} {B : ℕ} (M : Matrix (QuadB D B) (QuadB D B) ℂ) (s t : QuadB D B)
    (h : M s t ≠ 0) : 0 < colW D M t := by
  unfold colW
  calc (0 : ℝ) < ‖M s t‖ * (gw D s.1 / gw D t.1) :=
        mul_pos (norm_pos_iff.2 h) (div_pos (gw_pos' _) (gw_pos' _))
    _ ≤ ∑ s' : QuadB D B, ‖M s' t‖ * (gw D s'.1 / gw D t.1) :=
        Finset.single_le_sum (f := fun s' : QuadB D B => ‖M s' t‖ * (gw D s'.1 / gw D t.1))
          (fun s' _ => mul_nonneg (norm_nonneg _) (div_nonneg (gw_pos' _).le (gw_pos' _).le))
          (Finset.mem_univ s)

/-- A nonzero entry `M(s,t)` makes the weighted row sum at `s` positive (any `Setup`). -/
theorem rowW_pos {D : Setup} {B : ℕ} (M : Matrix (QuadB D B) (QuadB D B) ℂ) (s t : QuadB D B)
    (h : M s t ≠ 0) : 0 < rowW D M s := by
  unfold rowW
  calc (0 : ℝ) < ‖M s t‖ * (gw D t.1 / gw D s.1) :=
        mul_pos (norm_pos_iff.2 h) (div_pos (gw_pos' _) (gw_pos' _))
    _ ≤ ∑ t' : QuadB D B, ‖M s t'‖ * (gw D t'.1 / gw D s.1) :=
        Finset.single_le_sum (f := fun t' : QuadB D B => ‖M s t'‖ * (gw D t'.1 / gw D s.1))
          (fun t' _ => mul_nonneg (norm_nonneg _) (div_nonneg (gw_pos' _).le (gw_pos' _).le))
          (Finset.mem_univ t)

theorem colW_ne :
    colW (setup X0) (MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kComp X0 k0)) {i0} {i0} 1) qbT
      ≠ 0 :=
  (colW_pos _ qbS qbT entryc_ne).ne'

theorem rowW_ne :
    rowW (setup X0) (MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kComp X0 k0)) {i0} {i0} 1) qbS
      ≠ 0 :=
  (rowW_pos _ qbS qbT entryc_ne).ne'

/-- **B2 non-vacuity** (BoxB2.lean), witnessed by `X0, k0, f = 200, v0 = 1/100, L = A0 = 1, Cc = Ct = 4,
B = 1`, `St = I = {0}`, row `qbS`, column `qbT`. -/
theorem b2NonVac : BoxB2.B2NonVac := by
  refine ⟨X0, k0, 200, 1/100, 1, 1, 4, 4, 1, by rw [cmp_k0, Y_k0], bandHyp, by norm_num, ?_,
    by norm_num, fun _ => le_refl _, fun s hs => hs.1, by rw [Y_k0]; norm_num, by norm_num,
    psiComp_norm, psiComp_supp, {i0}, {i0}, qbS, qbT, by simp, by simp, colW_ne, rowW_ne⟩
  intro i
  rw [Vb_eq]
  norm_num

end B2nv
end T4nv
end Dirty

import RegDefs

namespace Reg.Vacuum
open Matrix
open scoped BigOperators

variable (D : Setup)

abbrev Pinned (s : State D) (w : Omega D) : Prop :=
  ∀ p ∈ grp s, w p = D.line (pos s) p

lemma prod_kd_ne_zero (T : Finset D.S) (w v : Omega D) :
    (∏ p ∈ T, kd (w p) (v p)) ≠ 0 ↔ ∀ p ∈ T, w p = v p := by
  classical
  simp [kd, Finset.prod_ne_zero_iff]

lemma xent_delta (x y : RegBasis D)
    (hc : ∀ p ∈ grp x.1.1 ∩ grp y.1.1,
      D.line (pos x.1.1) p = D.line (pos y.1.1) p) :
    Xent D x y = if x.1.2 = y.1.2 then 1 else 0 := by
  classical
  by_cases h : x.1.2 = y.1.2
  · rw [if_pos h]
    unfold Xent
    have ha : (∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ,
        kd (x.1.2 p) (y.1.2 p)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp [kd, congrFun h p]
    have hb : (∏ p ∈ grp x.1.1 \ grp y.1.1,
        kd (D.line (pos x.1.1) p) (y.1.2 p)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have e := x.2 p (Finset.mem_sdiff.mp hp).1
      simp [kd, ← e, congrFun h p]
    have hd : (∏ p ∈ grp y.1.1 \ grp x.1.1,
        kd (x.1.2 p) (D.line (pos y.1.1) p)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have e := y.2 p (Finset.mem_sdiff.mp hp).1
      simp [kd, ← e, congrFun h p]
    rw [ha, hb, hd, one_mul, one_mul]
  · rw [if_neg h]
    by_contra hn
    unfold Xent at hn
    have ha := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
    have hb := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
    have hd := (mul_ne_zero_iff.mp hn).2
    have ea := (prod_kd_ne_zero D _ _ _).mp ha
    have eb := (prod_kd_ne_zero D _ _ _).mp hb
    have ed := (prod_kd_ne_zero D _ _ _).mp hd
    apply h
    funext p
    by_cases hs : p ∈ grp x.1.1
    · by_cases ht : p ∈ grp y.1.1
      · exact (x.2 p hs).trans ((hc p (Finset.mem_inter.mpr ⟨hs, ht⟩)).trans (y.2 p ht).symm)
      · exact (x.2 p hs).trans (eb p (Finset.mem_sdiff.mpr ⟨hs, ht⟩))
    · by_cases ht : p ∈ grp y.1.1
      · exact (ed p (Finset.mem_sdiff.mpr ⟨ht, hs⟩)).trans (y.2 p ht).symm
      · exact ea p (by simp [hs, ht])

lemma bA_delta (A : Matrix (State D) (State D) ℂ) (hA : LinesAgree D A)
    (x y : RegBasis D) : bA D A x y = if x.1.2 = y.1.2 then A x.1.1 y.1.1 else 0 := by
  classical
  by_cases h : A x.1.1 y.1.1 = 0
  · simp [bA, h]
  · rw [bA, xent_delta D x y (hA _ _ h)]
    split_ifs <;> simp

noncomputable def weight : ℂ := ∏ p : D.S, ov D p
noncomputable def rootVec : RegBasis D → ℂ :=
  fun x => if pos x.1.1 = D.root then (C D : ℂ) else 0

lemma bu_eq : bu D = weight D • rootVec D := by
  classical
  funext x
  simp only [bu, weight, rootVec, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [mul_assoc, Finset.prod_mul_prod_compl, mul_comm]
  · simp

lemma star_ov (p : D.S) : star (ov D p) = ov D p := by simp [ov]

lemma ov_sq (p : D.S) : ov D p * ov D p = (n D p : ℂ)⁻¹ := by
  unfold ov
  rw [← Complex.ofReal_mul, ← mul_inv, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

lemma weight_sq : star (weight D) * weight D = (Fintype.card (Omega D) : ℂ)⁻¹ := by
  classical
  simp only [weight, star_prod, star_ov]
  rw [← Finset.prod_mul_distrib]
  simp_rw [ov_sq]
  rw [Finset.prod_inv_distrib]
  simp [Omega, Fintype.card_pi, n]

lemma aom_entry (A : Matrix (State D) (State D) ℂ) (w : Omega D) (s t : State D) :
    Aom D A w s t = if Pinned D s w then (if Pinned D t w then A s t else 0) else 0 := by
  classical
  simp only [Aom, PiOm, Matrix.diagonal_mul, Matrix.mul_diagonal, Pinned]
  split_ifs <;> simp_all

lemma uom_entry (w : Omega D) (s : State D) :
    uom D w s = if Pinned D s w then (if pos s = D.root then (C D : ℂ) else 0) else 0 := by
  classical
  unfold uom
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · by_cases hr : pos s = D.root
    · simp [hr, PiOm, Matrix.mulVec_single_one, Pinned]
    · simp [hr]
  · intro t ht hts
    by_cases hr : pos t = D.root
    · simp [hr, PiOm, Matrix.mulVec_single_one, Matrix.col, Matrix.diagonal, hts, Ne.symm hts]
    · simp [hr]
  · simp

end Reg.Vacuum

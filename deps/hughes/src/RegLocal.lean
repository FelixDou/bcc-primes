import RegChain

namespace Reg
open Matrix
open scoped BigOperators

theorem n_pos (D : Setup) (p : D.S) : 0 < n D p := Fintype.card_pos

@[simp] theorem star_ov (D : Setup) (p : D.S) : star (ov D p) = ov D p := by
  simp [ov]

theorem card_mul_ov_sq (D : Setup) (p : D.S) :
    (n D p : ℂ) * (ov D p * ov D p) = 1 := by
  have hn : (0 : ℝ) < n D p := by exact_mod_cast n_pos D p
  have hs : Real.sqrt (n D p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn)
  have hsq := Real.sq_sqrt (le_of_lt hn)
  have hr : (n D p : ℝ) * ((Real.sqrt (n D p : ℝ))⁻¹ *
      (Real.sqrt (n D p : ℝ))⁻¹) = 1 := by field_simp; nlinarith
  simpa [ov] using congrArg Complex.ofReal hr

@[simp] theorem Pvac_star (D : Setup) (p : D.S) (a b : D.L p) :
    star (Pvac D p a b) = Pvac D p a b := by simp [Pvac]

@[simp] theorem Pvac_symm (D : Setup) (p : D.S) (a b : D.L p) :
    Pvac D p b a = Pvac D p a b := rfl

@[simp] theorem Qvac_star (D : Setup) (p : D.S) (a b : D.L p) :
    star (Qvac D p a b) = Qvac D p a b := by
  classical
  simp [Qvac, Matrix.one_apply, star_sub]

theorem Qvac_symm (D : Setup) (p : D.S) (a b : D.L p) :
    Qvac D p b a = Qvac D p a b := by
  classical
  simp [Qvac, Matrix.one_apply, eq_comm]

theorem Pvac_sq (D : Setup) (p : D.S) : Pvac D p * Pvac D p = Pvac D p := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Pvac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := card_mul_ov_sq D p
  dsimp [n] at h
  calc
    _ = ((Fintype.card (D.L p) : ℂ) * (ov D p * ov D p)) * (ov D p * ov D p) := by ring
    _ = _ := by rw [h, one_mul]

theorem Qvac_sq (D : Setup) (p : D.S) : Qvac D p * Qvac D p = Qvac D p := by
  rw [Qvac, sub_mul, mul_sub, mul_sub, one_mul, mul_one, Pvac_sq]
  simp only [one_mul]
  abel

theorem Pvac_Qvac (D : Setup) (p : D.S) : Pvac D p * Qvac D p = 0 := by
  rw [Qvac, mul_sub, mul_one, Pvac_sq, sub_self]

theorem Qvac_Pvac (D : Setup) (p : D.S) : Qvac D p * Pvac D p = 0 := by
  rw [Qvac, sub_mul, one_mul, Pvac_sq, sub_self]

theorem Qvac_sum (D : Setup) (p : D.S) (a : D.L p) :
    ∑ b : D.L p, Qvac D p a b = 0 := by
  classical
  simp only [Qvac, Matrix.sub_apply, Matrix.one_apply, Pvac, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  change 1 - (n D p : ℂ) * (ov D p * ov D p) = 0
  rw [card_mul_ov_sq, sub_self]

noncomputable def frame (D : Setup) (p : D.S) (a : D.L p) (f : Option (D.L p)) : ℂ :=
  f.elim (ov D p) (fun l => Qvac D p a l)

@[simp] theorem frame_none (D : Setup) (p : D.S) (a : D.L p) :
    frame D p a none = ov D p := rfl
@[simp] theorem frame_some (D : Setup) (p : D.S) (a l : D.L p) :
    frame D p a (some l) = Qvac D p a l := rfl
@[simp] theorem star_frame (D : Setup) (p : D.S) (a : D.L p) (f : Option (D.L p)) :
    star (frame D p a f) = frame D p a f := by cases f <;> simp

theorem frame_complete (D : Setup) (p : D.S) (a b : D.L p) :
    ∑ f : Option (D.L p), frame D p a f * star (frame D p b f) = kd a b := by
  classical
  rw [Fintype.sum_option]
  simp only [frame_none, frame_some, star_ov, Qvac_star]
  have h := congrArg (fun M : Matrix (D.L p) (D.L p) ℂ => M a b) (Qvac_sq D p)
  simp only [Matrix.mul_apply] at h
  have hr : (∑ l : D.L p, Qvac D p a l * Qvac D p b l) =
      ∑ l : D.L p, Qvac D p a l * Qvac D p l b := by
    apply Finset.sum_congr rfl
    intro l _
    rw [Qvac_symm D p b l]
  rw [hr]
  rw [h]
  simp [Qvac, Pvac, Matrix.one_apply, kd]

theorem proj_frame (D : Setup) (p : D.S) (a : D.L p)
    (f : Option (D.L p)) (excited : Bool) :
    (∑ b : D.L p, (if excited then Qvac D p a b else Pvac D p a b) * frame D p b f) =
    if excited = f.isSome then frame D p a f else 0 := by
  classical
  cases excited
  · cases f with
    | none =>
      simp only [Bool.false_eq_true, ite_false, Option.isSome_none, frame_none, ite_true]
      simp only [Pvac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h := card_mul_ov_sq D p
      dsimp [n] at h
      calc
        _ = ((Fintype.card (D.L p) : ℂ) * (ov D p * ov D p)) * ov D p := by ring
        _ = _ := by rw [h, one_mul]
    | some l =>
      simpa only [Bool.false_eq_true, ite_false, Option.isSome_some, frame_some, Matrix.mul_apply, Matrix.zero_apply] using
        congrArg (fun M : Matrix (D.L p) (D.L p) ℂ => M a l) (Pvac_Qvac D p)
  · cases f with
    | none =>
      simp only [Bool.true_eq, ite_true, Option.isSome_none, Bool.true_eq_false, ite_false, frame_none]
      rw [← Finset.sum_mul, Qvac_sum, zero_mul]
      simp
    | some l =>
      simpa only [Bool.true_eq, ite_true, Option.isSome_some, frame_some, Matrix.mul_apply] using
        congrArg (fun M : Matrix (D.L p) (D.L p) ℂ => M a l) (Qvac_sq D p)

end Reg

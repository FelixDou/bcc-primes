import RegNormTools

set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

noncomputable def inclusion {α : Type} [DecidableEq α] (P : α → Prop) :
    Matrix α {i // P i} ℂ := fun i a => kd i a.1

theorem inclusion_mulVec {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (x : {i // P i} → ℂ) (i : α) :
    (inclusion P *ᵥ x) i = if hi : P i then x ⟨i,hi⟩ else 0 := by
  classical
  unfold Matrix.mulVec dotProduct
  by_cases hi : P i
  · rw [dif_pos hi]
    rw [Finset.sum_eq_single (⟨i,hi⟩ : {i // P i})]
    · simp [inclusion, kd]
    · intro b _ hb
      have hn : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      simp [inclusion, kd, hn]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro b _
    have hn : i ≠ b.1 := fun h => hi (h ▸ b.2)
    simp [inclusion, kd, hn]

theorem inclusion_adjoint_mulVec {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (y : α → ℂ) :
    (inclusion P)ᴴ *ᵥ y = fun a : {i // P i} => y a.1 := by
  classical
  funext a
  simp [Matrix.mulVec, dotProduct, inclusion, kd, Matrix.conjTranspose_apply]

theorem inclusion_range {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    inclusion P * (inclusion P)ᴴ = diagonal (fun i => if P i then (1 : ℂ) else 0) := by
  classical
  ext i j
  change (inclusion P *ᵥ (fun a => star (inclusion P j a))) i = _
  rw [inclusion_mulVec]
  by_cases hi : P i <;> by_cases hij : i = j <;>
    simp [hi, hij, Ne.symm, inclusion, kd, Matrix.diagonal_apply]

theorem inclusion_restrict {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (M : Matrix α α ℂ) :
    (inclusion P)ᴴ * M * inclusion P = M.submatrix Subtype.val Subtype.val := by
  classical
  ext a b
  simp [Matrix.mul_apply, inclusion, kd, Matrix.conjTranspose_apply, Matrix.submatrix_apply]

theorem inclusion_norm {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (x : {i // P i} → ℂ) :
    normSq (inclusion P *ᵥ x) = normSq x := by
  have h : inclusion P *ᵥ x = fun i => if hi : P i then x ⟨i,hi⟩ else 0 :=
    funext (inclusion_mulVec P x)
  rw [h, normSq_extend]

theorem compression_bound {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Matrix α β ℂ) (hT : T * Tᴴ = 1)
    (P : β → Prop) [DecidablePred P] (M : Matrix {i // P i} {i // P i} ℂ)
    (c : ℝ) (hM : IsBound M c) :
    IsBound ((T * inclusion P) * M * (T * inclusion P)ᴴ) c := by
  classical
  refine ⟨hM.1, fun x => ?_⟩
  let U := T * inclusion P
  have hu (y : {i // P i} → ℂ) : normSq (U *ᵥ y) ≤ normSq y := by
    dsimp [U]
    rw [← Matrix.mulVec_mulVec]
    exact (coisometry_contract T hT _).trans_eq (inclusion_norm P y)
  have hua (x : α → ℂ) : normSq (Uᴴ *ᵥ x) ≤ normSq x := by
    dsimp [U]
    rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, inclusion_adjoint_mulVec]
    exact (normSq_subtype_le P _).trans_eq (coisometry_adjoint_norm T hT x)
  change normSq ((U * M * Uᴴ) *ᵥ x) ≤ _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (hu _).trans ((hM.2 _).trans (mul_le_mul_of_nonneg_left (hua x) (sq_nonneg c)))

end Reg

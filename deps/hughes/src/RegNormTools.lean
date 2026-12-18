import RegChain

set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

theorem normSq_nonneg {α : Type} [Fintype α] (x : α → ℂ) : 0 ≤ normSq x := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖)

theorem normSq_re_dot {α : Type} [Fintype α] (x : α → ℂ) :
    normSq x = (star x ⬝ᵥ x).re := by
  simp only [normSq, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp [Complex.star_def, Complex.mul_re, Complex.normSq_apply]
  <;> ring

theorem adjoint_dot {α β : Type} [Fintype α] [Fintype β]
    (T : Matrix α β ℂ) (x : α → ℂ) (y : β → ℂ) :
    star (Tᴴ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (T *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

theorem coisometry_adjoint_norm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α β ℂ) (hT : T * Tᴴ = 1) (x : α → ℂ) :
    normSq (Tᴴ *ᵥ x) = normSq x := by
  rw [normSq_re_dot, adjoint_dot, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec,
    ← normSq_re_dot]

theorem coisometry_contract {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (T : Matrix α β ℂ) (hT : T * Tᴴ = 1) (y : β → ℂ) :
    normSq (T *ᵥ y) ≤ normSq y := by
  have hpos := normSq_nonneg (y - Tᴴ *ᵥ (T *ᵥ y))
  have hp : normSq (y - Tᴴ *ᵥ (T *ᵥ y)) = normSq y - normSq (T *ᵥ y) := by
    rw [normSq_re_dot, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have ha := adjoint_dot T (T *ᵥ y) y
    have hb : star y ⬝ᵥ (Tᴴ *ᵥ (T *ᵥ y)) = star (T *ᵥ y) ⬝ᵥ (T *ᵥ y) := by
      rw [star_dotProduct, ha]
      exact (star_dotProduct _ _).symm
    rw [ha, hb, Complex.sub_re, Complex.sub_re, Complex.sub_re,
      ← normSq_re_dot, ← normSq_re_dot, ← normSq_re_dot,
      coisometry_adjoint_norm T hT]
    ring
  rw [hp] at hpos
  linarith

theorem normSq_subtype_le {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (x : α → ℂ) : normSq (fun i : {i // P i} => x i.1) ≤ normSq x := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype P (fun i => ‖x i‖ ^ 2)
  have hn : 0 ≤ ∑ i : {i // ¬ P i}, ‖x i.1‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  unfold normSq
  dsimp only
  linarith

theorem normSq_extend {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (x : {i // P i} → ℂ) :
    normSq (fun i => if hi : P i then x ⟨i,hi⟩ else 0) = normSq x := by
  classical
  let y : α → ℂ := fun i => if hi : P i then x ⟨i,hi⟩ else 0
  have h := Fintype.sum_subtype_add_sum_subtype P (fun i => ‖y i‖ ^ 2)
  have hy1 (i : {i // P i}) : y i.1 = x i := by dsimp [y]; rw [dif_pos i.2]
  have hy2 (i : {i // ¬ P i}) : y i.1 = 0 := by dsimp [y]; rw [dif_neg i.2]
  simp_rw [hy1, hy2] at h
  simpa [normSq, y] using h.symm

end Reg

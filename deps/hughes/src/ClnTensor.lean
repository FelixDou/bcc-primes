import ClnBlock

/-!
# Toolkit for lem:clean: G5, Kronecker products

`isBound_kronecker`: `IsBound V a → IsBound W b → IsBound (V ⊗ₖ W) (a b)`, through
`V ⊗ₖ W = (V ⊗ₖ 1)(1 ⊗ₖ W)` (`Matrix.mul_kronecker_mul`), each factor block-diagonal (G1b) with
blocks that are reindexings of `V`, resp. `W` (G1a).
`isBound_kronecker_submatrix`: the same bound for any submatrix along injections, e.g. a matrix
that equals `V ⊗ₖ Vᴴ` after a permutation of columns (the shape of the paper line 765).
-/

namespace Cln

open Matrix Reg
open scoped Kronecker

theorem isBound_kronecker_one_right {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq p] (V : Matrix m n ℂ) {a : ℝ} (hV : IsBound V a) :
    IsBound (V ⊗ₖ (1 : Matrix p p ℂ)) a := by
  classical
  refine isBound_of_blocks _ (fun x : m × p => x.2) (fun y : n × p => y.2) hV.1 ?_ ?_
  · intro x y hne
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hne]
  · intro b
    have he : blk (V ⊗ₖ (1 : Matrix p p ℂ)) (fun x : m × p => x.2) (fun y : n × p => y.2) b b =
        V.submatrix (fun x : {x : m × p // x.2 = b} => x.1.1)
          (fun y : {y : n × p // y.2 = b} => y.1.1) := by
      ext x y
      have hxy : x.1.2 = y.1.2 := x.2.trans y.2.symm
      simp only [blk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [hxy, Matrix.one_apply_eq, mul_one]
    rw [he]
    refine isBound_submatrix V hV _ _ ?_ ?_
    · intro x x' h; exact Subtype.ext (Prod.ext h (x.2.trans x'.2.symm))
    · intro y y' h; exact Subtype.ext (Prod.ext h (y.2.trans y'.2.symm))

theorem isBound_kronecker_one_left {n p q : Type} [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] (W : Matrix p q ℂ) {b : ℝ} (hW : IsBound W b) :
    IsBound ((1 : Matrix n n ℂ) ⊗ₖ W) b := by
  classical
  refine isBound_of_blocks _ (fun x : n × p => x.1) (fun y : n × q => y.1) hW.1 ?_ ?_
  · intro x y hne
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hne]
  · intro c
    have he : blk ((1 : Matrix n n ℂ) ⊗ₖ W) (fun x : n × p => x.1) (fun y : n × q => y.1) c c =
        W.submatrix (fun x : {x : n × p // x.1 = c} => x.1.2)
          (fun y : {y : n × q // y.1 = c} => y.1.2) := by
      ext x y
      have hxy : x.1.1 = y.1.1 := x.2.trans y.2.symm
      simp only [blk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [hxy, Matrix.one_apply_eq, one_mul]
    rw [he]
    refine isBound_submatrix W hW _ _ ?_ ?_
    · intro x x' h; exact Subtype.ext (Prod.ext (x.2.trans x'.2.symm) h)
    · intro y y' h; exact Subtype.ext (Prod.ext (y.2.trans y'.2.symm) h)

/-- (G5) `‖V ⊗ W‖ ≤ ‖V‖ ‖W‖`. -/
theorem isBound_kronecker {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq p] (V : Matrix m n ℂ) (W : Matrix p q ℂ) {a b : ℝ}
    (hV : IsBound V a) (hW : IsBound W b) : IsBound (V ⊗ₖ W) (a * b) := by
  have he : V ⊗ₖ W = (V ⊗ₖ (1 : Matrix p p ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ W) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [he]
  exact isBound_mul (isBound_kronecker_one_right V hV) (isBound_kronecker_one_left W hW)

/-- (G5) Any reindexing of `V ⊗ W` along injections (for instance a permutation of columns). -/
theorem isBound_kronecker_submatrix {m n p q m' k' : Type} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [Fintype m'] [Fintype k'] [DecidableEq n] [DecidableEq p]
    (V : Matrix m n ℂ) (W : Matrix p q ℂ) {a b : ℝ} (hV : IsBound V a) (hW : IsBound W b)
    (f : m' → m × p) (g : k' → n × q) (hf : Function.Injective f) (hg : Function.Injective g) :
    IsBound ((V ⊗ₖ W).submatrix f g) (a * b) :=
  isBound_submatrix _ (isBound_kronecker V W hV hW) f g hf hg

/-- (G5, the shape of line 765) A matrix `X` on `(R₁ × R₂) × (C₁ × C₂)` with
`X (k₁,k₂) (l₁,l₂) = V k₁ l₂ * Vᴴ k₂ l₁` is bounded by `a²` when `V` is bounded by `a`. -/
theorem isBound_det_shape {r c : Type} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (V : Matrix r c ℂ) {a : ℝ} (hV : IsBound V a) (X : Matrix (r × c) (r × c) ℂ)
    (hX : ∀ k₁ k₂ l₁ l₂, X (k₁, k₂) (l₁, l₂) = V k₁ l₂ * star (V l₁ k₂)) :
    IsBound X (a * a) := by
  have he : X = (V ⊗ₖ Vᴴ).submatrix id (fun l : r × c => (l.2, l.1)) := by
    ext ⟨k₁, k₂⟩ ⟨l₁, l₂⟩
    simp [hX, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  rw [he]
  refine isBound_kronecker_submatrix V Vᴴ hV (isBound_conjTranspose hV) _ _
    Function.injective_id ?_
  intro l l' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

end Cln

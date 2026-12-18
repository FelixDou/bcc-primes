import Mathlib

namespace Reg.Vacuum.Finite
open Matrix
open scoped BigOperators

variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable (p : I × W → Prop) [DecidablePred p]

noncomputable def extend (v : Subtype p → ℂ) (a : I × W) : ℂ :=
  if h : p a then v ⟨a,h⟩ else 0

lemma extend_at (v : Subtype p → ℂ) (a : Subtype p) : extend p v a.1 = v a := by
  simp [extend, a.2]

lemma sum_extend (v : Subtype p → ℂ) :
    ∑ a : I × W, extend p v a = ∑ a : Subtype p, v a := by
  classical
  calc
    _ = ∑ a ∈ Finset.univ.filter p, extend p v a := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : p a <;> simp [extend, h]
    _ = ∑ a : Subtype p, extend p v a.1 :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by simp only [extend_at]

lemma sum_fibre (v : Subtype p → ℂ) (w : W) (f : I → ℂ) :
    (∑ y : Subtype p, (if w = y.1.2 then f y.1.1 else 0) * v y) =
      ∑ t : I, f t * extend p v (t,w) := by
  classical
  rw [← sum_extend p]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t ht
  have e : (fun w' => extend p (fun y => (if w = y.1.2 then f y.1.1 else 0) * v y) (t,w')) =
      (fun w' => if w = w' then f t * extend p v (t,w') else 0) := by
    funext w'
    by_cases hp : p (t,w') <;> by_cases hw : w = w' <;> simp [extend, hp, hw]
  simp only [e]
  simp

lemma inner_extend (v z : Subtype p → ℂ) :
    (∑ w : W, ∑ s : I, star (extend p v (s,w)) * extend p z (s,w)) =
      star v ⬝ᵥ z := by
  classical
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type (fun a : I × W => star (extend p v a) * extend p z a)]
  have e : (fun a => star (extend p v a) * extend p z a) =
      extend p (fun a => star (v a) * z a) := by
    funext a
    by_cases h : p a <;> simp [extend, h]
  rw [e, sum_extend]
  rfl

noncomputable def fibre (A : Matrix I I ℂ) (w : W) : Matrix I I ℂ :=
  fun s t => if p (s,w) then (if p (t,w) then A s t else 0) else 0

noncomputable def reg (A : Matrix I I ℂ) : Matrix (Subtype p) (Subtype p) ℂ :=
  fun x y => if x.1.2 = y.1.2 then A x.1.1 y.1.1 else 0

lemma intertwine (A : Matrix I I ℂ) (v : Subtype p → ℂ) (w : W) (s : I) :
    extend p (reg p A *ᵥ v) (s,w) =
      (fibre p A w *ᵥ (fun t => extend p v (t,w))) s := by
  classical
  by_cases h : p (s,w)
  · simp only [extend, h, dite_eq_left, Matrix.mulVec, dotProduct, reg]
    rw [sum_fibre p]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hp : p (t,w) <;> simp [fibre, h, hp, extend]
  · simp only [extend, h, dite_eq_right, Matrix.mulVec, dotProduct]
    simp [fibre, h]

lemma reg_adjoint (A : Matrix I I ℂ) : reg p Aᴴ = (reg p A)ᴴ := by
  classical
  ext x y
  by_cases h : x.1.2 = y.1.2 <;> simp [reg, Matrix.conjTranspose_apply, h, Ne.symm, eq_comm]

lemma fibre_adjoint (A : Matrix I I ℂ) (w : W) :
    fibre p Aᴴ w = (fibre p A w)ᴴ := by
  classical
  ext s t
  by_cases hs : p (s,w) <;> by_cases ht : p (t,w) <;>
    simp [fibre, hs, ht, Matrix.conjTranspose_apply]

lemma intertwine_aa (A : Matrix I I ℂ) (v : Subtype p → ℂ) (w : W) :
    (fun s => extend p ((reg p A * (reg p A)ᴴ) *ᵥ v) (s,w)) =
      (fibre p A w * (fibre p A w)ᴴ) *ᵥ (fun s => extend p v (s,w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [← reg_adjoint]
  funext s
  rw [intertwine]
  have e : (fun t => extend p (reg p Aᴴ *ᵥ v) (t,w)) =
      (fibre p Aᴴ w) *ᵥ (fun t => extend p v (t,w)) := by
    funext t
    exact intertwine p _ _ _ _
  rw [e, fibre_adjoint]

lemma intertwine_pow (A : Matrix I I ℂ) (v : Subtype p → ℂ) (w : W) (R : ℕ) :
    (fun s => extend p ((reg p A * (reg p A)ᴴ)^R *ᵥ v) (s,w)) =
      (fibre p A w * (fibre p A w)ᴴ)^R *ᵥ (fun s => extend p v (s,w)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ', pow_succ']
    rw [← Matrix.mulVec_mulVec v (reg p A * (reg p A)ᴴ)]
    rw [← Matrix.mulVec_mulVec (fun s => extend p v (s,w))
      (fibre p A w * (fibre p A w)ᴴ)]
    rw [intertwine_aa, ih]

lemma moment_transfer (A : Matrix I I ℂ) (v : Subtype p → ℂ) (R : ℕ) :
    (∑ w : W, star (fun s => extend p v (s,w)) ⬝ᵥ
      ((fibre p A w * (fibre p A w)ᴴ)^R *ᵥ (fun s => extend p v (s,w)))) =
      star v ⬝ᵥ ((reg p A * (reg p A)ᴴ)^R *ᵥ v) := by
  simp_rw [← intertwine_pow]
  exact inner_extend p _ _

end Reg.Vacuum.Finite

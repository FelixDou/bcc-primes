import RegFibres

set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

theorem reg_ext_free (D : Setup) (x y : RegBasis D) (hs : x.1.1 = y.1.1)
    (hw : ∀ p ∈ regs x.1.1, x.1.2 p = y.1.2 p) : x = y := by
  apply Subtype.ext
  apply Prod.ext hs
  funext p
  by_cases hp : p ∈ regs x.1.1
  · exact hw p hp
  · have hx := x.2 p (by simpa [regs] using hp)
    have hy := y.2 p (by simpa [regs, ← hs] using hp)
    rw [hx, hy, hs]

theorem iota_coisometry (D : Setup) : iota D * (iota D)ᴴ = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply, sum_quad]
  simp only [Matrix.conjTranspose_apply]
  simp only [star_iota]
  simp only [iota_at]
  by_cases hs : x.1.1 = y.1.1
  · have hr :
        (∑ s : State D, ∑ f : QuadAt D s,
          (if x.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (x.1.2 p.1) (f p) else 0) *
          (if y.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (y.1.2 p.1) (f p) else 0)) =
        ∑ f : QuadAt D x.1.1,
          (∏ p : ↑(regs x.1.1), frame D p.1 (x.1.2 p.1) (f p)) *
          (∏ p : ↑(regs x.1.1), frame D p.1 (y.1.2 p.1) (f p)) := by
      simp [← hs, ite_mul, mul_ite]
    rw [hr]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (p : ↑(regs x.1.1)) (f : Option (D.L p.1)) =>
      frame D p.1 (x.1.2 p.1) f * frame D p.1 (y.1.2 p.1) f)]
    have hf (p : ↑(regs x.1.1)) :
        (∑ f : Option (D.L p.1), frame D p.1 (x.1.2 p.1) f * frame D p.1 (y.1.2 p.1) f) =
        kd (x.1.2 p.1) (y.1.2 p.1) := by
      simpa only [star_frame] using frame_complete D p.1 (x.1.2 p.1) (y.1.2 p.1)
    simp_rw [hf]
    simp only [kd, Finset.prod_ite_zero, Finset.prod_const_one, Matrix.one_apply]
    have heq : (∀ p : ↑(regs x.1.1), p ∈ Finset.univ → x.1.2 p.1 = y.1.2 p.1) ↔ x = y := by
      constructor
      · intro h
        exact reg_ext_free D x y hs (fun p hp => h ⟨p,hp⟩ (Finset.mem_univ _))
      · rintro rfl p _
        rfl
    simp only [heq]
  · have hz (s : State D) (f : QuadAt D s) :
        (if x.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (x.1.2 p.1) (f p) else 0) *
        (if y.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (y.1.2 p.1) (f p) else 0) = 0 := by
      split_ifs with hx hy
      · exact (hs (hx.trans hy.symm)).elim
      all_goals simp
    simp_rw [hz]
    have hxy : x ≠ y := fun h => hs (congrArg (fun a : RegBasis D => a.1.1) h)
    simp [Matrix.one_apply, hxy]

end Reg

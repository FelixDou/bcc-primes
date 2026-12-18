import RegFullQuad
import RegCoisometry

set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

theorem double_tensor_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (B p)]
    (F : ∀ p, A p → B p → ℂ) :
    (∑ f : ∀ p, A p, ∑ g : ∀ p, B p, ∏ p, F p (f p) (g p)) =
    ∏ p, ∑ a, ∑ b, F p a b := by
  have h (f : ∀ p, A p) : (∑ g : ∀ p, B p, ∏ p, F p (f p) (g p)) =
      ∏ p, ∑ b, F p (f p) b := (Fintype.prod_sum (fun p b => F p (f p) b)).symm
  simp_rw [h]
  exact (Fintype.prod_sum (fun p a => ∑ b, F p a b)).symm

theorem full_asi (D : Setup) (AAA : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (x y : RegBasis D) :
    ASI D AAA St I x y = AAA x.1.1 y.1.1 *
      ∏ p, localASI D x.1.1 y.1.1 St I x.1.2 y.1.2 p := by
  classical
  unfold ASI localASI
  rw [prod_three]
  ring

theorem lift_entry (D : Setup) (AAA : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (x y : RegBasis D) :
    (iota D * MSI D AAA St I * (iota D)ᴴ) x y =
      AAA x.1.1 y.1.1 * ∏ p, localASI D x.1.1 y.1.1 St I x.1.2 y.1.2 p := by
  classical
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_fullQuad]
  simp_rw [Matrix.mul_apply, Finset.mul_sum, sum_fullQuad D]
  simp only [Matrix.conjTranspose_apply]
  simp only [star_iota]
  simp only [full_iota, full_msi]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hterm (f : FullQuadAt D x.1.1) (g : FullQuadAt D y.1.1) :
      (∏ p, localLift D x.1.1 x.1.2 p (f p).1) *
        ((AAA x.1.1 y.1.1 * ∏ p, localMSI D x.1.1 y.1.1 St I p (f p).1 (g p).1) *
        (∏ p, localLift D y.1.1 y.1.2 p (g p).1)) =
      AAA x.1.1 y.1.1 * ∏ p,
        localLift D x.1.1 x.1.2 p (f p).1 *
        localMSI D x.1.1 y.1.1 St I p (f p).1 (g p).1 *
        localLift D y.1.1 y.1.2 p (g p).1 := by
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [double_tensor_sum (fun (p : D.S) (f : QSite D x.1.1 p) (g : QSite D y.1.1 p) =>
    localLift D x.1.1 x.1.2 p f.1 * localMSI D x.1.1 y.1.1 St I p f.1 g.1 *
      localLift D y.1.1 y.1.2 p g.1)]
  simp_rw [local_lift_sum]

theorem lift_main : Lift := by
  intro D AAA
  refine ⟨?_, iota_coisometry D⟩
  intro St I
  ext x y
  rw [full_asi, lift_entry]

end Reg

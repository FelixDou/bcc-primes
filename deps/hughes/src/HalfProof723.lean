import MsPins

namespace Proof723
open Complex Finset

 theorem hurwitz_half_two :
    HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 2 = (Real.pi : ℂ) ^ 2 / 2 := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
    (N := 2) (s := 2) (by norm_num)
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hprime : Nat.primeFactors 2 = {2} := Nat.prime_two.primeFactors
  have hz : (1 : DirichletCharacter ℂ 2) 0 = 0 := MulChar.map_zero _
  have hcircle : ZMod.toAddCircle (1 : ZMod 2) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, ZMod.val_one'' (by decide : (2 : ℕ) ≠ 1)]
    norm_num
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction,
    ZMod.LFunction, huniv, hprime, Finset.prod_singleton] at h
  norm_num [hz, hcircle, Complex.cpow_neg, Complex.cpow_ofNat,
    riemannZeta_two] at h
  linear_combination 4 * h

end Proof723

import RegVacuum
import RegNormBand249
import RegNormFactor249
import RegNormSq249

/-!
# `Reg.VacuumNorm` (n17, lem:vacuum second part, the paper line 703)
-/

namespace Reg.Norm249

open Finset

theorem vacuumNorm : Reg.VacuumNorm := by
  intro D hV hnu
  have hnu0 : ∀ p, 0 ≤ nu D p := fun p => inv_nonneg.mpr (mul_nonneg (hV _) (Nat.cast_nonneg _))
  have hband0 : ∀ i : Fin D.K, 0 ≤ ∑ p ∈ univ.filter (fun p => D.band p = i), nu D p :=
    fun i => sum_nonneg (fun p _ => hnu0 p)
  have heq := normSq_bu_eq D hV
  have hle : ∑ G ∈ univ.filter (IsG D),
        ∏ i : Fin D.K, (((D.J + 1).factorial : ℝ) * ∏ p ∈ G.filter (fun p => D.band p = i), nu D p)
      ≤ ∏ i : Fin D.K, (∑ p ∈ univ.filter (fun p => D.band p = i), nu D p) ^ (D.J + 1) := by
    rw [sum_isG_prod D (fun i T => ((D.J + 1).factorial : ℝ) * ∏ p ∈ T, nu D p)]
    apply prod_le_prod₀
    · intro i _
      exact sum_nonneg (fun T _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg (fun p _ => hnu0 p)))
    · intro i _
      rw [← mul_sum]
      exact factorial_mul_esymm_le (nu D) _ (fun p _ => hnu0 p) (D.J + 1)
  have hprod : ∏ i : Fin D.K, (∑ p ∈ univ.filter (fun p => D.band p = i), nu D p) ^ (D.J + 1) ≤ 1 :=
    prod_le_one₀ (fun i _ => pow_nonneg (hband0 i) _) (fun i _ => pow_le_one₀ (hband0 i) (hnu i))
  refine ⟨heq, hle, hprod, ?_⟩
  rw [heq]
  exact hle.trans hprod

end Reg.Norm249

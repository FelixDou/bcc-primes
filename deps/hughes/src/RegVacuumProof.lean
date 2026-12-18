import RegVacuum
import RegVacuumCoordinates
import RegVacuumFinite

namespace Reg.Vacuum
open Matrix
open scoped BigOperators

lemma identity : Reg.VacuumIdentity := by
  classical
  intro D A hA R
  let p : State D × Omega D → Prop := fun a => Pinned D a.1 a.2
  have hb : Finite.reg p A = bA D A := by
    ext x y
    exact (bA_delta D A hA x y).symm
  have hf (w : Omega D) : Finite.fibre p A w = Aom D A w := by
    ext s t
    exact (aom_entry D A w s t).symm
  have hu (w : Omega D) : (fun s => Finite.extend p (rootVec D) (s,w)) = uom D w := by
    funext s
    rw [uom_entry]
    simp only [Finite.extend, p, rootVec]
    split_ifs <;> rfl
  have hm := Finite.moment_transfer p A (rootVec D) R
  simp only [hb, hf, hu] at hm
  unfold Reg.moment
  rw [hm, bu_eq]
  rw [Matrix.mulVec_smul]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, mul_comm (weight D) (star (weight D)), weight_sq]

end Reg.Vacuum

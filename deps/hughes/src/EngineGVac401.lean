import EngineGParts
import RegVacuumCoordinates
import RegVacuumFinite

/-!
# Proof of `EngineGParts.VacG` (n25): the per-list vacuum identity

Core's proof of `Reg.VacuumIdentity` (RegVacuumProof.lean, verified there) with the
root vector restricted to the list `G`. `Reg.Vacuum.Finite.moment_transfer` holds for every vector
on the register basis; here it is applied to `rootVecG D G = C · 1_{pos = root ∧ grp = G}`, whose
fibre over `ω` is `u_{ω,G}` (`uomG_entry`) and whose multiple `weight · rootVecG` is `u_G`
(`uG_eq`). `weight_sq` gives the factor `(card Ω)⁻¹`. Only `LinesAgree` is used (through
`Reg.Vacuum.bA_delta`).
-/

namespace EngineGVac401

open Reg Matrix Engine

/-- `C` on the register vectors of the states `(e_1, G)`, `0` elsewhere. -/
noncomputable def rootVecG (D : Setup) (G : Finset D.S) : RegBasis D → ℂ :=
  fun x => if pos x.1.1 = D.root ∧ grp x.1.1 = G then (C D : ℂ) else 0

theorem uG_eq (D : Setup) (G : Finset D.S) :
    uG D G = Reg.Vacuum.weight D • rootVecG D G := by
  funext x
  simp only [uG, bu, Reg.Vacuum.weight, rootVecG, Pi.smul_apply, smul_eq_mul]
  by_cases hg : grp x.1.1 = G
  · by_cases hr : pos x.1.1 = D.root
    · rw [if_pos hg, if_pos hr, if_pos ⟨hr, hg⟩, mul_assoc, Finset.prod_mul_prod_compl,
        mul_comm]
    · rw [if_pos hg, if_neg hr, if_neg (fun h => hr h.1), mul_zero]
  · rw [if_neg hg, if_neg (fun h => hg h.2), mul_zero]

theorem uomG_entry (D : Setup) (G : Finset D.S) (w : Omega D) (s : State D) :
    uomG D w G s = if Reg.Vacuum.Pinned D s w then
      (if pos s = D.root ∧ grp s = G then (C D : ℂ) else 0) else 0 := by
  classical
  unfold uomG
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · by_cases hr : pos s = D.root ∧ grp s = G
    · simp [hr, PiOm, Matrix.mulVec_single_one, Reg.Vacuum.Pinned]
    · simp only [if_neg hr, Pi.zero_apply, ite_self]
  · intro t _ hts
    by_cases hr : pos t = D.root ∧ grp t = G
    · simp [hr, PiOm, Matrix.mulVec_single_one, Matrix.col, Matrix.diagonal, hts, Ne.symm hts]
    · simp only [if_neg hr, Pi.zero_apply]
  · simp

theorem vacG : EngineGParts.VacG := by
  classical
  intro D A hA R G
  let p : State D × Omega D → Prop := fun a => Reg.Vacuum.Pinned D a.1 a.2
  have hb : Reg.Vacuum.Finite.reg p A = bA D A := by
    ext x y
    exact (Reg.Vacuum.bA_delta D A hA x y).symm
  have hf (w : Omega D) : Reg.Vacuum.Finite.fibre p A w = Aom D A w := by
    ext s t
    exact (Reg.Vacuum.aom_entry D A w s t).symm
  have hu (w : Omega D) :
      (fun s => Reg.Vacuum.Finite.extend p (rootVecG D G) (s, w)) = uomG D w G := by
    funext s
    rw [uomG_entry]
    simp only [Reg.Vacuum.Finite.extend, p, rootVecG]
    split_ifs <;> rfl
  have hm := Reg.Vacuum.Finite.moment_transfer p A (rootVecG D G) R
  simp only [hb, hf, hu] at hm
  unfold momentG
  rw [hm, uG_eq]
  rw [Matrix.mulVec_smul]
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, mul_comm (Reg.Vacuum.weight D) (star (Reg.Vacuum.weight D)),
    Reg.Vacuum.weight_sq]

end EngineGVac401

import EngineGParts
import RegSector

/-!
# Proof of `EngineGParts.SectorG` (n27): `Π_0 u_G = u_G`

`Π_0` is block-diagonal in the state (`PiB D B x y = 0` unless `x.1.1 = y.1.1`), and `u_G` is `bu`
on the states with list `G` and `0` elsewhere, so `(Π_0 u_G)(x)` is `(Π_0 bu)(x) = bu(x)` when the
list of `x` is `G` and `0` otherwise. `Π_0 bu = bu` is Core's `Reg.PiB_bu` (RegSector.lean).
-/

namespace EngineGSector401

open Reg Matrix Engine

theorem sectorG : EngineGParts.SectorG := by
  intro D G
  funext x
  have h := congrFun (PiB_bu (D := D)) x
  simp only [Matrix.mulVec, dotProduct] at h ⊢
  by_cases hg : grp x.1.1 = G
  · have key : ∀ y : RegBasis D, PiB D 0 x y * uG D G y = PiB D 0 x y * bu D y := by
      intro y
      by_cases hxy : x.1.1 = y.1.1
      · have hy : grp y.1.1 = G := by rw [← hxy]; exact hg
        simp only [uG, if_pos hy]
      · have h0 : PiB D 0 x y = 0 := by
          simp only [PiB, if_neg hxy]
        rw [h0, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl (fun y _ => key y), h]
    simp only [uG, if_pos hg]
  · have key : ∀ y : RegBasis D, PiB D 0 x y * uG D G y = 0 := by
      intro y
      by_cases hxy : x.1.1 = y.1.1
      · have hy : ¬ grp y.1.1 = G := by rw [← hxy]; exact hg
        simp only [uG, if_neg hy, mul_zero]
      · have h0 : PiB D 0 x y = 0 := by
          simp only [PiB, if_neg hxy]
        rw [h0, zero_mul]
    rw [Finset.sum_congr rfl (fun y _ => key y), Finset.sum_const_zero]
    simp only [uG, if_neg hg]

end EngineGSector401

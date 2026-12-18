import RootGoodPinsProof
import RootFinitePinsProof
import RootStatePinsProof
namespace RootPinsProof
open Reg Count Dirty Engine EngineRoot Matrix
open RootGoodPinsProof RootFinitePinsProof RootStatePinsProof

theorem listpin (X : Data) (x y : State (setup X)) :
    (JoinedG X (grp x) (grp y) ↔ Joined (setup X) x y) ∧
    DprodG X (grp x) (grp y) = Dprod X x y ∧
    aprodG X (grp x) (grp y) = aprod X x y ∧
    bprodG X (grp x) (grp y) = bprod X x y := ⟨Iff.rfl,rfl,rfl,rfl⟩

open Classical in
theorem kernelpin (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B) :
    KK X k L A0 ν A B x y = kNuRaw X k ν A B x y - kNuComp X k L A0 ν A B x y ∧
    KK X k L A0 ν A B x y =
      if JoinedG X (grpA x) (grpA y) then
        (edgeC X : ℂ) * PsiNu k L A0 ν (posA x) (posA y)
          (DprodG X (grpA x) (grpA y)) (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
      else 0 := by
  classical
  refine ⟨rfl,?_⟩
  unfold KK kNuRaw kNuComp PsiNu
  split_ifs <;> ring

theorem pins : EngineRoot.Pins := by
  classical
  refine ⟨listpin,kernelpin,boxsmall,instance_pin,good_fixed,integer_root,zsmall,zeroMoment,vol,
    boxzeroA,boxzeroB,boxzero,boxneg,boxfraction,boxtiny,zsmallT,grootzero,zzeros,zzeroA,
    no_states,edgezero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro ν P h; simp [h]
  · intro q; simp
  · intro q; simp
  all_goals norm_num

end RootPinsProof

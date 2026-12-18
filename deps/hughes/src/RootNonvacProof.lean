import RootNonvac
import RootPins
namespace RootNonvacProof
open Reg Count Dirty Engine EngineRoot

theorem z (h : EngineRoot.Pins) : ZNonvac := by
  rcases h with ⟨_,_,_,_,_,_,hz,_⟩
  unfold ZNonvac
  rw [hz]
  norm_num [e1]

theorem a : ANonvac := by
  unfold ANonvac
  have hs : Real.sqrt ((1:ℝ)/1099511627776)=1/1048576 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have he : Real.exp 1 ^ (-(1/4000:ℝ)) = Real.exp (-(1/4000:ℝ)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have he' : Real.exp (-(1/4000:ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  norm_num [hs,he,he']

end RootNonvacProof

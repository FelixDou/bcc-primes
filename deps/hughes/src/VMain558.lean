import VInstance558
namespace V558
open Reg Count Dirty Engine EngineRoot EnginePair

theorem main : EnginePair.NonvacV := by
  refine ⟨1,21,by norm_num,2,1/10,3/10,2,1/20,600,1,1,1,1,5,psi,?_,
    psi_smooth,psi_compact,psi_bound,psi_zero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,psi_one,?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro xstar
    let t : ℕ := max ⌈xstar⌉₊ (10^30)
    have ht : 10^30 ≤ t := le_max_right _ _
    have hxt : xstar ≤ (t : ℝ) := (Nat.le_ceil xstar).trans (by exact_mod_cast le_max_left ⌈xstar⌉₊ (10^30))
    have htL := (scale_bounds t ht).2.1
    have hLexp : vl t ≤ Real.exp (vl t) := by linarith [Real.add_one_le_exp (vl t)]
    exact ⟨Real.exp (vl t),hxt.trans (htL.trans hLexp),instance_for t ht⟩
end V558

import H613Construct
namespace HeadV613
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

theorem main : EngineHead.NonvacH := by
  refine ⟨1,21,by norm_num,2,1/10,3/10,2,1/20,600,1,1,1,1,5,1/32,psi,?_,
    psi_smooth,psi_compact,psi_bound,psi_zero,psi_one,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    psi_pins,?_⟩
  · norm_num [psi]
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
    obtain ⟨hL2,htL,_⟩ := scale_bounds t ht
    have hLexp : vl t ≤ Real.exp (vl t) := by linarith [Real.add_one_le_exp (vl t)]
    refine ⟨Real.exp (vl t),hxt.trans (htL.trans hLexp),by linarith,?_⟩
    obtain ⟨X,hX,k,M,N,α,β,hroot,hJ,hV,hM,hN,hbudget,hαs,hαb,hβs,hβb,hP,hηeq,hη,hpins,hY,
      a,b,hab,haη,hbη,m,kk,r,s,hm,hkk,hr,hs,hαm,hαr,hβkk,hβs',hraw⟩ := instance_for t ht
    refine ⟨X,hX,k,M,N,1,1,fun _ => 1,α,β,hroot,hJ,hV,hM,hN,hbudget,?_,hαs,hαb,hβs,hβb,
      rfl,rfl,fun _ => rfl,⟨m,hαm⟩,⟨kk,hβkk⟩,?_,hηeq,hη,hpins,hY,
      a,b,hab,haη,hbη,m,kk,r,s,hm,hkk,hr,hs,hαm,hαr,hβkk,hβs',hraw⟩
    · intro p
      norm_num
    · intro i
      obtain ⟨p,hp⟩ := hP i
      exact ⟨p,hp,rfl⟩
end HeadV613

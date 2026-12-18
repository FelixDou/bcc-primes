import Cof2T3

/-! Local proof of `Cof2T3.T3Split`. -/

namespace Cof2T3SplitProof

open Dirty EngineEnd Finset Cof2Plan Cof2T3

theorem t3split : T3Split := by
  intro X ξ γ fa ν x κ J
  unfold Cells Strip
  rw [Finset.sum_filter_add_sum_filter_not]
  unfold Pairs Sn
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Nat.sum_divisorsAntidiagonal (fun a b => term X ξ γ fa ν x κ a b)]
    have key : ∀ d ∈ n.divisors, term X ξ γ fa ν x κ d (n / d) =
        ((if x ^ (1 / 5 : ℝ) < (d : ℝ) then
            mu d * ArcsMS.RZ (Rough.Zc x κ) d *
              (cU (x ^ (1 / 5 : ℝ)) (n / d) * ArcsMS.RZ (Rough.Zc x κ) (n / d))
          else 0 : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
      intro d hd
      have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      unfold term coef
      rw [hdn]
      congr 1
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rfl
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    rw [Nat.mem_divisorsAntidiagonal] at hpa hpb
    exact hab (hpa.1.symm.trans hpb.1)

end Cof2T3SplitProof

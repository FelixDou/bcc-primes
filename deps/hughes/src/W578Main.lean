import EndTargets
import W578Gen

/-!
# W578Main: proof of `EngineEnd.W` (the paper line 1035, exact union bound)

Each band factor of `EngineEnd.wAB` is `W578.local_bound` with `P = Dirty.P X i` (primes, so positive),
`a = (a i).1 ∈ P`, `V = Dirty.Vb X i`; the bands are combined by `W578.one_sub_prod_le_sum`.
-/

namespace W578

open Dirty EngineEnd

theorem W_holds : EngineEnd.W := by
  intro X a b
  have hloc := fun i : Fin X.K =>
    local_bound (P X i) (fun p hp => (Finset.mem_filter.1 hp).2.pos) (a i).1 (b i).1 (a i).2
      X.J (Vb X i) rfl _ rfl
  unfold wAB
  refine ⟨Finset.prod_nonneg (fun i _ => (hloc i).1),
    Finset.prod_le_one₀ (fun i _ => (hloc i).1) (fun i _ => (hloc i).2.1), ?_⟩
  exact (one_sub_prod_le_sum _ _ (fun i _ => (hloc i).1) (fun i _ => (hloc i).2.1)).trans
    (Finset.sum_le_sum (fun i _ => (hloc i).2.2))

end W578

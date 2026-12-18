import CofPins

namespace CofSigNorm954
open Finset

theorem sigNorm : CofPins.SigNorm := by
  intro ξ hξ n
  unfold EngineEnd.sig
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun p _ => norm_nonneg _)
  intro p hp
  exact hξ p (Nat.prime_of_mem_primeFactors hp)


end CofSigNorm954

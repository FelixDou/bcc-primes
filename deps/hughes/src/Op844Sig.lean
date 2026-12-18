import MajFoldPlan

/-!
Proof of the frozen `ArcsFold.ArcsMJ.SigChar` (the paper lines 1054-1057).

sig σ n = ∏_{p ∣ n prime} σ p. For squarefree n the product of the prime factors is n,
and a Dirichlet character is multiplicative, so ∏_{p ∣ n} χ(p) = χ(n).
-/

namespace Op844Sig

open scoped BigOperators

/-- For squarefree n, χ(n) is the product of χ(p) over the prime factors of n. -/
lemma char_prod (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : Squarefree n) :
    χ (n : ZMod q) = ∏ p ∈ n.primeFactors, χ (p : ZMod q) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [Nat.cast_prod, map_prod]

theorem sigChar : ArcsFold.ArcsMJ.SigChar := by
  intro q χ ξ n hn
  have hχ := char_prod q χ n hn
  refine ⟨?_, ?_⟩
  · show (∏ p ∈ n.primeFactors, (ξ p * χ (p : ZMod q))) =
        (∏ p ∈ n.primeFactors, ξ p) * χ (n : ZMod q)
    rw [Finset.prod_mul_distrib, hχ]
  · show (∏ p ∈ n.primeFactors, ((starRingEnd ℂ) (ξ p) * χ (p : ZMod q))) =
        (starRingEnd ℂ) (∏ p ∈ n.primeFactors, ξ p) * χ (n : ZMod q)
    rw [Finset.prod_mul_distrib, hχ, map_prod]

end Op844Sig

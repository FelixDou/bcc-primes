import BCCInfinitude
import BCCCount
import BCCTransfer

/-!
# Quantitative supplement for the same BCC problem

There is a single k≥2 and a constant d>0 such that every sufficiently
large interval (x,2x] contains at least d*x/(log x)^2 BCC primes p for
which p+2 is squarefree with exactly k distinct prime factors.
-/

open Filter

theorem BCC.squarefree_lower_bound :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop,
      d * x / (Real.log x)^2 ≤ ((BCC.Counting.family k x).card : ℝ) :=
  BCC.Counting.of_comparison (BCC.comparison LFunction_ne_zero_of_half_lt_re)

/-- The explicit comparison used in the supplementary, written asymptotic. -/
theorem BCC.band_estimate : BCC.Transfer.Estimate :=
  BCC.Transfer.transfer (BCC.comparison LFunction_ne_zero_of_half_lt_re)

#print BCC.Transfer.Estimate
#print axioms BCC.band_estimate
#print BCC.Counting.family
#check BCC.squarefree_lower_bound
#print axioms BCC.squarefree_lower_bound


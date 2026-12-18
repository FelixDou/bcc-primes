import BCCTarget
import BCCTransferStatement

/-!
# Independent mathematical specification

Both imports declare definitions over Mathlib alone. The quantitative family
and bound are repeated here, so the definitions and their dependencies
can be exported in a process that never loads the proof.
This module shares names with the proof. Compile it separately.
-/

namespace BCC.Counting
open Finset
open scoped Classical

noncomputable def family (k : ℕ) (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter fun p =>
    p.Prime ∧ (∀ q ∈ (p+2).primeFactors, q%4 = 3) ∧
      Squarefree (p+2) ∧ (p+2).primeFactors.card = k

end BCC.Counting

open Filter

def BCC.LowerBound : Prop :=
    ∃ k : ℕ, 2 ≤ k ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop,
      d * x / (Real.log x)^2 ≤ ((BCC.Counting.family k x).card : ℝ)

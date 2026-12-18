import BCCTarget
import BCCComparison
import Main

/-!
# Bujalance–Cirre–Conder primes

Jones and Zvonkin, INTEGERS 25 (2025), A75, Conjecture 1, p. 2.
The statement of OMA.solution below agrees verbatim with the pinned
OMA.S_arxiv_2401_00270.main target. No statement template is imported.
Main supplies the proof of Dirichlet L-function nonvanishing from the
compact formalization of Levent Alpöge's argument.
-/

theorem OMA.solution : {p : ℕ | p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3}.Infinite :=
  BCC.of_nonvanishing LFunction_ne_zero_of_half_lt_re

/-- Kernel type check against the independently elaborated, Mathlib-only statement. -/
theorem BCC.exact_target : BCC.Target := OMA.solution

#check OMA.solution
#print axioms BCC.exact_target
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms OMA.solution


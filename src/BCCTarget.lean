import Mathlib

/-!
The proposition copied from OMA.S_arxiv_2401_00270.main (credit @jarrettbranch,
Left to Solve, commit edb36c897a058b5c3e58d24f45a231d6799adeb7) is
elaborated with only Mathlib present, as in the original statement.
-/

def BCC.Target : Prop :=
  {p : ℕ | p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3}.Infinite


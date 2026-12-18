import BCCBand
import BCCCofactor
import BCCProgressions

/-! The exact infinitude target using the second comparison of Hughes, Theorem 12. -/

namespace BCC

theorem of_cofactor (h : ThmCof.Std2Body) :
    {p : ℕ | p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3}.Infinite :=
  OMA.R_arxiv_2401_00270_R2.main (Cofactor.h1 h) Progressions.h2 Band.h3

end BCC

#print axioms BCC.Cofactor.h1
#print axioms BCC.Progressions.h2
#print axioms BCC.Band.h3
#print axioms BCC.of_cofactor


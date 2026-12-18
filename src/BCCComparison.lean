import BCCEngine
import BCCAtCofactor
import AuditCof2Final
import AuditNS
import AuditTC

/-!
# The cofactor comparison from the analytic estimates

This file follows the compositions AuditNoShiuFinal, AuditCof2Final,
AuditRoughFinal and AuditThmCofFinal in Scott D. Hughes,
chowla-shifted-primes-lean v1.0.0 (copyright 2026 Scott D. Hughes,
Apache 2.0). The engine and rough-number inputs are proved in this
project from nonvanishing. The only remaining hypothesis will be
supplied by the external Dirichlet L-function theorem.
-/

set_option autoImplicit false
namespace BCC

theorem rough (h : DirichletLNonvanishingRightOfHalf) : Rough.RoughABody :=
  AuditRO.n7 (Mobius.mu h)

theorem first (h : DirichletLNonvanishingRightOfHalf) : Cof.CofBody :=
  AuditNS.n42 (engine h) AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody (rough h) AuditEngineFinal.vin

theorem second (h : DirichletLNonvanishingRightOfHalf) : Cof2.Cof2Body :=
  AuditNoShiu.rootNoShiu AuditC2.n37 AuditC2.n58 AuditC2.n62 AuditC2.n60 AuditC2.n47 AuditC2.n49
    AuditC2.n52 (engine h) AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody (rough h) AuditEngineFinal.vin

theorem comparison (h : DirichletLNonvanishingRightOfHalf) : ThmCof.Std2Body :=
  let hl := AuditTC.n44 (AuditTC.n39 (first h)) (AuditTC.n41 (second h))
  (AuditTC.n47 hl.1 hl.2).2

theorem of_nonvanishing (h : DirichletLNonvanishingRightOfHalf) :
    {p : ℕ | p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3}.Infinite :=
  of_cofactor (comparison h)

end BCC

#print axioms BCC.comparison
#print axioms BCC.of_nonvanishing


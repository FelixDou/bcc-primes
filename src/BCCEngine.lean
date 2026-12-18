import BCCMobius
import BCCZeta
import AuditEngineFinal

/-!
# Combining the estimates with the major arcs and the engine

This uses the composition of CheckAL, CheckAR, CheckMJ and AuditEngineFinal
from Scott D. Hughes, chowla-shifted-primes-lean v1.0.0 (copyright 2026
Scott D. Hughes, Apache 2.0). Here the needed estimates are supplied directly.
-/

set_option autoImplicit false
namespace BCC

theorem arc (h : DirichletLNonvanishingRightOfHalf) : ArcsAL.ArcL2Body :=
  AuditAL.n10 (Frequency.zbody h) AuditArcs.s2body
    (AuditMS.n9 (Mobius.mstt h)) AuditMV.n4

theorem major (h : DirichletLNonvanishingRightOfHalf) : EngineAsm.MajBodyIn :=
  Eq.mp MajProbe.majBody (CheckMJ.maj CheckAR.arcIntFit (Eq.mpr AuditRecut.b9
    (CheckAR.arcInt CheckAL.mvmaj (CheckAR.arcL2B (arc h)))) MajProbe.arcMeas)

theorem engine (h : DirichletLNonvanishingRightOfHalf) : EngineAsm.EngineBody :=
  AuditEA.n36 AuditHeadline.hbody (major h) AuditEngineFinal.vin

end BCC
#print axioms BCC.engine

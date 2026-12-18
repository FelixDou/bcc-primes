import AuditEA
import EngAsmCheck
import AuditHeadline
import AuditMertensFinal

/-!
Final composition of the outside audit of Engine: Theorem thm:engine as frozen
(`EngineAsm.EngineBody`, EngAsmDefs sha256 35dc7096…), modulo the four named literature inputs only.

* `AuditEA.n36 : EngineAsm.EngAsm` is the module's root (assembled from the constituent proof modules).
* `AuditHeadline.hbody : EngineHead.HBody` (Headline and everything below it; no literature input).
* `EngAsmCheck.majBodyIn` : the major arcs from Ford (zeta and Hurwitz), Khale and IK (5.80) (MajArcs).
* `vin` : (U1) from V1 and V3 of Mertens.
-/

namespace AuditEngineFinal

theorem vin : EngineAsm.VIn :=
  EngAsmCheck.vin_of AuditMertensFinal.v1.2.2 AuditMertensFinal.v3.2.2

theorem engineBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) : EngineAsm.EngineBody :=
  AuditEA.n36 AuditHeadline.hbody (EngAsmCheck.majBodyIn hF hk hf hs) vin

end AuditEngineFinal

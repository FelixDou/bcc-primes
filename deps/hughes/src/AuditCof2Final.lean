import AuditC2
import AuditNoShiu
import AuditEngineFinal
import AuditTypeIFinal
import AuditRoughFinal

/-!
Audit composition for Cofactor2. `AuditC2.n39 : Cof2.Main` is the module's root
(assembled from the constituent proof modules). The five hypotheses of `Cof2.Main`
other than `ShiuTau3` are discharged by the earlier audits:
* `AuditEngineFinal.engineBody` (Engine) and `AuditEngineFinal.vin` (V1, V3 of Mertens);
* `AuditTypeIFinal.typeIBody`, `AuditTypeIFinal.apBody` (TypeI, no hypothesis);
* `AuditRoughFinal.roughA` (Rough, from Khale and Ford).

`cof2Body` is the frozen target with its hypotheses discharged. `cof2BodyNoShiu` is the same conclusion WITHOUT
Shiu's bound: `AuditNoShiu.rootNoShiu` is the root proof (`Cof2PlanBRoot.root`)
with the unused `_hShiu` binder removed (mk_noshiu.py, three asserted textual changes), applied to the
assembled audit theorems of the seven plan nodes.
-/

namespace AuditCof2Final

/-- The second bound of (eq:cofactorg), modulo the four literature inputs of thm:engine and Shiu's bound. -/
theorem cof2Body (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Cof2.Cof2Body :=
  AuditC2.n39 (AuditEngineFinal.engineBody hF hk hf hs) AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody
    (AuditRoughFinal.roughA hk hf) AuditEngineFinal.vin hShiu

/-- The same, without Shiu's bound: modulo the four literature inputs of thm:engine only. -/
theorem cof2BodyNoShiu (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) : Cof2.Cof2Body :=
  AuditNoShiu.rootNoShiu AuditC2.n37 AuditC2.n58 AuditC2.n62 AuditC2.n60 AuditC2.n47 AuditC2.n49 AuditC2.n52
    (AuditEngineFinal.engineBody hF hk hf hs) AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody
    (AuditRoughFinal.roughA hk hf) AuditEngineFinal.vin

end AuditCof2Final

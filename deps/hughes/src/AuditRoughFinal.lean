import AuditRO
import AuditMS

/-!
Audit composition for Rough. `AuditRO.n7 : Rough.MainA`, `AuditRO.n5 : Rough.Main`
(the module's two targets, assembled from the last verified proof of every node they use), `AuditMS.n10 :
ArcsMS.MuKF` (audited in Mellin).
-/

namespace AuditRoughFinal

/-- lem:rough in the form its two uses need, from Khale's and Ford's theorems only. -/
theorem roughA (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) : Rough.RoughABody :=
  AuditRO.n7 (AuditMS.n10 hk hf)

/-- lem:rough as printed, from the classical bound for `M(x)` (named input `MuVP`). -/
theorem rough (h : Rough.MuVP) : Rough.RoughBody := AuditRO.n5 h

end AuditRoughFinal

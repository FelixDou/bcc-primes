import AuditTI
import TypeICheck

/-!
Outside audit of TypeI: the three targets, with no hypothesis, and the top-level audit's composition probe
(`TypeICheck`: the band hypotheses of the frozen thm:engine give `TypeI.Bands`; `VIn` gives `Vb ≤ v1`).
-/
namespace AuditTypeIFinal

theorem apBody : TypeI.ApBody := AuditTI.n11
theorem lsBody : TypeI.LsBody := AuditTI.n12
theorem typeIBody : TypeI.TypeIBody := AuditTI.n13

end AuditTypeIFinal

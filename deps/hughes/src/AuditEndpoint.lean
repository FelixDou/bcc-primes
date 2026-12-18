import AuditOperator
import AuditEnd

/-!
Composition of the outside audits: the closed inputs of Endpoint from the audited operator bound,
and the operator headline with no hypothesis left.
-/
namespace AuditEndpoint

theorem inputs : EngineEnd.Inputs := ⟨AuditOperator.kbound, AuditPair.n32⟩
theorem bij : EngineEnd.Bij := AuditEnd.n28
theorem w : EngineEnd.W := AuditEnd.n34
theorem obody : EngineEnd.OBody := AuditEnd.n37 inputs

end AuditEndpoint

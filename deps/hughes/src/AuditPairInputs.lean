import AuditMomentAR
import PairTargets

/-!
Outside audit, bridge to Pairing: the closed inputs of that stage, from the audited proofs.
`EnginePair.Inputs = Engine.H ∧ EngineRoot.Z ∧ EngineRoot.EmptyWindow461 ∧ EnginePair.MomentAR`.
-/
namespace AuditPairInputs

theorem momentAR : EnginePair.MomentAR := AuditMomentAR.momentar

theorem inputs : EnginePair.Inputs :=
  ⟨AuditEngine.h, AuditRoot.n10, AuditRoot.n20, momentAR⟩

end AuditPairInputs

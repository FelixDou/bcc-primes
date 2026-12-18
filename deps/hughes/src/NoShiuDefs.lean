import CofDefs

/-!
# NoShiuDefs: the first bound of (eq:cofactorg) without Shiu's theorem (top-level audit's frozen target, NoShiu)

`Cof.Main` (CofDefs, Cofactor) is
`EngineBody → TypeIBody → ApBody → RoughABody → VIn → ShiuTau3 → CofBody`; it is closed and audited.
`NoShiu.Main` is the same implication with the hypothesis `Cof.ShiuTau3` deleted, and nothing else changed:
the same `Cof.CofBody`, the same five hypotheses, in the same order. The paper (line 197) names Shiu's theorem
as an input of (eq:cofactorg); this stage asks whether the Lean proof can do without it.
-/

namespace NoShiu

/-- `Cof.Main` without `Cof.ShiuTau3`. -/
def Main : Prop :=
  EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody → EngineAsm.VIn → Cof.CofBody

end NoShiu

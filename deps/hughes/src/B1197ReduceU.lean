import ReduceBundled958
import FbTau958
import CofBridgeBandsOf954R2

/-! Bundle wrapper: `CofPlan.Reduce` from the node `CofPlan.PrimeBounds` (--uses), with FbTau and
BandsOf proved inside by the unchanged proofs of Cofactor (cof n72, n48). Composition only. -/

namespace B1197ReduceU

theorem reduce_of (hPB : CofPlan.PrimeBounds) : CofPlan.Reduce :=
  ReduceBundled958.reduce hPB FbTau958.fbTau CofBridgeBandsOf954R2.main

end B1197ReduceU

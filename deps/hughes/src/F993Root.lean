import F993Assembly
import F993ClassSplit
import F993ClassLoss
import F993FixedPrimeTail
import F993PairIdentity
import F993CorrectionFinal
import F993SmoothFactor
import F993MainBound
import F993LargeTail

/-!
unit : CofPlan.TypeITerm (n81) in one gate job.
The eight inputs of the n81 assembly that are not yet closed (n150 ClassSplit, n152 ClassLoss,
n159 FixedPrimeTail, n161 PairIdentity, n162 PairCorrectionBound, n163 SmoothFactorBound,
n165 MainBound, n135 LargeTail) are proved here from the local proofs, renamed to fresh
F993* modules and namespaces. The fifteen closed inputs are hypotheses, in `--uses` order:
n70 n72 n113 n116 n117 n140 n145 n147 n160 n130 n131 n133 n48 n49 n109.
-/
namespace F993Root

theorem typeI_direct
    (hPrime : CofPlan.PrimeBounds) (hFb : CofPlan.FbTau)
    (hSum : CofTypeI959.SummatoryTau) (hMom : CofTypeI959.HigherMoments)
    (hCoeff : CofTypeI959.Coefficients) (hTrunc : CofTypeI959.Truncation)
    (hRes : CofTypeI959.ResidueClasses) (hAffine : CofTypeI959.AffineProgression)
    (hVr : CofTypeI959.VrFactor)
    (hRegroup : CofTypeIAssembly972.Regroup) (hError : CofTypeIAssembly972.ClassError)
    (hClassMain : CofTypeIAssembly972.ClassMain)
    (hBands : CofBridge.BandsOf) (hVb : CofBridge.VbOf) (hSig : CofPins.SigNorm) :
    CofPlan.TypeITerm :=
  F993TypeIProof.typeI_of hPrime hFb hSum hMom hCoeff hTrunc hRes hAffine
    F993ClassSplit.main (F993ClassLoss.main hSum) F993FixedTail.main hVr
    F993PairIdentity.main (F993CorrectionB.main hPrime) (F993Smooth.main hPrime)
    F993MainBound.main hRegroup hError hClassMain F993LargeTail.main hBands hVb hSig


end F993Root

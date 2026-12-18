import MajFoldPlan

/-!
The root of the paper lines 1041-1081, composed solely from the frozen
intermediates. The two analytic inputs and ArcMeas remain inside Maj.
-/
namespace MajFoldRoot845

open ArcsFold.ArcsMJ

theorem root_of
    (hParam : ArcParam) (hIntegral : QMajIntegral) (hSplit : S0Split)
    (hChars : CharExpand) (hSig : SigChar) (hConj : AdmConj)
    (hSupport : AdmSupport) (hKernel : KernelSum) (hPoint : ArcPoint)
    (hAssembly : MajAssembly) : Maj := by
  intro hFit hInt hMeas
  have hPointBody : ArcPointBody :=
    hPoint hParam hSplit hChars hSig hConj hSupport hKernel hFit hInt
  exact hAssembly hIntegral hPointBody hMeas

end MajFoldRoot845

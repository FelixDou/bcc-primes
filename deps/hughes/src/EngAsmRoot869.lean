import EngAsmPlan

/-!
# EngAsmRoot869: the root composition for `EngineAsm.EngAsm` (n36)

the paper Theorem thm:engine, lines 829-835; Cauchy in h, lines 881-883;
constants line 1039 and Remark rem:order.

The theorem assumes exactly the seven frozen statements of EngAsmPlan.lean
(sha256 1df57d7e7a7551729a5e85b0611b5220ed988fa5f7708a46989155babe293031),
in the `--uses` order of the plan: n39 PartUnity, n45 AdmBasic, n48 ScaleFit,
n49 DyadicSplit, n50 CauchyStep, n58 QBound, n59 Assembly.
No lemma is proved here: QBound turns HBody, MajBodyIn, VIn (the antecedents of
EngAsm) and AdmBasic into QEstimate, and Assembly turns the six intermediates into
EngineBody. Fresh namespace; no definition is restated.
-/

namespace EngAsmRoot869

open EngineAsm

theorem engAsm (hPU : Plan.PartUnity) (hAdm : Plan.AdmBasic) (hSF : Plan.ScaleFit)
    (hDS : Plan.DyadicSplit) (hCS : Plan.CauchyStep) (hQB : Plan.QBound)
    (hAsm : Plan.Assembly) : EngineAsm.EngAsm :=
  fun hH hMaj hV => hAsm hPU hAdm hSF hDS hCS (hQB hAdm hH hMaj hV)

end EngAsmRoot869

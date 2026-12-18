import ArcsFoldPlan
-- (the paper line 1066): root of the target ArcsFold.ArcsMJ.ArcInt (n71).
-- It only applies the assumed frozen statements, in the order of --uses: n87, n77, n80, n81.

namespace ArcIntRoot824

theorem arcInt_of_parts (hAsm : ArcsFold.ArcsMJ.ArcIntAssembly)
    (hSup : ArcsFold.ArcsMJ.BlSup) (hTail : ArcsFold.ArcsMJ.ArcIntTail)
    (hMain : ArcsFold.ArcsMJ.ArcIntMain) : ArcsFold.ArcsMJ.ArcInt :=
  hAsm hSup hTail hMain

end ArcIntRoot824

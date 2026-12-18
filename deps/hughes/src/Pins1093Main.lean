import PlanDefsPins
import Pins1093Fix
import Pins1093H

/-! Kernel proof of the frozen pin `Cof2PlanPins2.PlanDefsPins` (node n99): the singleton
fixture `Pfix`/`Wfix` and all 145 numbered values, from the lemma modules `Pins1093Base`, `Pins1093A`-`H`.
Fresh namespace `Pins1093`; imports only the frozen `PlanDefsPins` (and through it `Cof2Plan`). -/

namespace Pins1093

open Cof2Plan Finset

theorem planDefsPins : Cof2PlanPins2.PlanDefsPins := by
  refine ⟨Pfix, Wfix, Pfix_points, ?_⟩
  intro X0 Xb Xf Xeq Xgap
  exact ⟨MU0, MU1, MU2, MU4, MU6, MU30, M0a, M0b, M0c, M0d, M0e,
    PF11, PF12, PF13, PF14, PF15, PF16, PF17, PF18, PF19, PF20, PF21,
    CU22, CU23, CU24, CU25, CU26, CU27, CU28, CU29,
    PP30, PP31, PP32, PP33, PP34, PP35, PP36,
    T137, T138, T139, T140, T141, T142, T143, T144, T145, T146, T147,
    T248, T249, T250, T251, T252, T253, T254, T255, T256, T257, T258, T259,
    T360, T361, T362, T363, T364, T365, T366, T367, T368,
    ME69, ME70, ME71, ME72, ME73, ME74, ME75, ME76, ME77, ME78,
    W1A79, W1A80, W1A81, W1A82, W1A83, W1A84,
    W185, W186, W187, W188, W189, W190, W191,
    W292, W293, W294, W295, W296, W297, W298, W299, W2100,
    W1AE101, W1AE102,
    WM103, WM104, WM105, WM106, WM107, WM108, WM109, WM110,
    SN111 Pfix Wfix, SN112 Pfix Wfix, SN113 Pfix Wfix, SN114 Pfix Wfix, SN115 Pfix Wfix, SN116 Pfix Wfix,
    SN117 Pfix Wfix, SN118 Pfix Wfix,
    TI119 Pfix Wfix, TI120 Pfix Wfix, TI121 Pfix Wfix, TI122 Pfix Wfix, TI123 Pfix Wfix, TI124 Pfix Wfix,
    TI125 Pfix Wfix, TI126 Pfix Wfix, TI127 Pfix Wfix,
    MT128 Pfix Wfix, MT129 Pfix Wfix, MT130 Pfix Wfix, MT131 Pfix Wfix, MT132 Pfix Wfix, MT133 Pfix Wfix,
    MT134 Pfix Wfix, MT135 Pfix Wfix, MT136 Pfix Wfix, MT137 Pfix Wfix, MT138 Pfix Wfix,
    BH139 Pfix Wfix, BH140 Pfix Wfix, BH141 Pfix Wfix, BH142 Pfix Wfix, BH143 Pfix Wfix, BH144 Pfix Wfix⟩

end Pins1093

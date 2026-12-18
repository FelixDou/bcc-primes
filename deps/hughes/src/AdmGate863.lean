import EngAsmPlan
import AdmBasic851

/-! Adapter for n45, the paper lines 821-826.
AdmBasic851 is unchanged. The frozen interface is definitionally its statement.
-/

namespace EngineAsm.Gate863

theorem admBasic : EngineAsm.Plan.AdmBasic := AdmBasic851.admBasic

end EngineAsm.Gate863

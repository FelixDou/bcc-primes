import EngineH

namespace Engine

open Matrix

theorem h_nonvac : HNonVac := by
  norm_num [HNonVac, Reg.normSq, dotProduct]

end Engine

import EnginePos

namespace EnginePosProof399

theorem p1 (h1 : EnginePos.PartI) (h2 : EnginePos.PartII)
    (h3 : EnginePos.PartIII) (h4 : EnginePos.PartIV) : EnginePos.P1 :=
  fun ν u c v d h => ⟨h1 ν u c v d h, h2 ν u c v d h,
    h3 ν u c v d h, h4 ν u c v d h⟩

end EnginePosProof399

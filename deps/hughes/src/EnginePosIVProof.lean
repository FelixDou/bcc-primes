import EnginePosIVLine
import EnginePosIVCount

namespace EnginePosIVProof
open Reg Count Dirty Matrix Engine EnginePos

theorem partIV : EnginePos.PartIV := by
  intro ν u c v d hyp p hp hn
  exact ⟨fun z hz => EnginePosIVLine.divisibility ν u c v d hyp.2.2.2.2.2 p hn z hz,
    fun lam => EnginePosIVCount.count p ν hn lam⟩

end EnginePosIVProof

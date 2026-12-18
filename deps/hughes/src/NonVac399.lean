import EnginePos

namespace EnginePosProof399
open Reg Count Dirty Matrix Engine EnginePos

theorem nonvac : PNonVac := by
  refine ⟨2, 3, 1, 2, 1, e1, (1, 1), ⟨1, 1, fun _ => 1, fun _ => 1, cmpM1 2 1 1⟩, 2, 1, 1, 1, 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨3, by norm_num, by decide⟩, rfl, ?_, ?_, ?_⟩
  · unfold Hyp; decide
  · unfold Cnu Primitive e1; decide
  · unfold Cnu Primitive; decide
  · unfold gE Primitive e1; decide
  · unfold gE Primitive; decide
  · unfold gE e1; decide
  · unfold Count.det e1; decide
  · decide
  · have hd : Count.det e1 (1, 1) = 1 := by unfold Count.det e1; decide
    unfold PsiRaw env
    simp only [hd]
    norm_num
  · have hd : Count.det (gE 2 3 1 2 1 e1) (gE 2 3 1 2 1 (1, 1)) = -2 := by
      unfold Count.det gE e1; decide
    unfold PsiRawNu envNu
    simp only [hd]
    norm_num

end EnginePosProof399

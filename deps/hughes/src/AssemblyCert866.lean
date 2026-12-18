import EngAsmPlan

namespace EngineAsm.AssemblyCert866

theorem block_regroup (M N Y P Q R : Real) (hY : Not (Y = 0)) :
    (5 * M * N / Y) * P * (Q * (Y * M * N) * R) =
      5 * Q * P * (M * N)^2 * R := by
  field_simp [hY]
  <;> ring

theorem half_twice (F : Real) : -F / 2 + -F / 2 = -F := by ring

theorem final_exponent (D : Real) : 1 - (2 * D + 2) / 2 = -D := by ring

theorem final_constant (K : Real) : 2 * (K + 1) + 1 = 2 * K + 3 := by ring

end EngineAsm.AssemblyCert866

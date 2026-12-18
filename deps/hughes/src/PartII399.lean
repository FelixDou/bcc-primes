import EnginePos

namespace EnginePosProof399
open Count Engine EnginePos

theorem determinant (ν u c v d : ℤ) (h : u * d - c * v = 1) (z w : Vec) :
    det (gE ν u c v d z) (gE ν u c v d w) = -ν * det z w := by
  unfold det gE
  dsimp
  linear_combination -ν * (z.1 * w.2 - z.2 * w.1) * h

theorem coordinates (ν u c v d : ℤ) (h : u * d - c * v = 1) (hu : u ≠ 0)
    (z : Vec) :
    ((gE ν u c v d z).1 : ℝ) = (u : ℝ) * tau ((ν : ℝ) * c / u) z ∧
    ((gE ν u c v d z).2 : ℝ) = (v : ℝ) * tau ((ν : ℝ) * c / u) z - (ν : ℝ) * z.2 / u := by
  have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  have hR : (u : ℝ) * d - (c : ℝ) * v = 1 := by exact_mod_cast h
  unfold gE tau
  push_cast
  constructor
  · field_simp
  · field_simp
    linear_combination -(ν : ℝ) * (z.2 : ℝ) * hR

theorem partII : PartII := by
  intro ν u c v d h
  rcases h with ⟨_, hu, _, _, _, hdet⟩
  exact ⟨determinant ν u c v d hdet, coordinates ν u c v d hdet (by omega)⟩

end EnginePosProof399

import Mathlib

namespace RoughAlgebra958

theorem identity {R : Type*} [CommRing R] (m a z : R) (h : m * z = 1) :
    m = a + a - (a * a) * z + (m - a) * (1 - a * z) := by
  calc
    m = m + a * (1 - m * z) := by rw [h]; ring
    _ = a + a - (a * a) * z + (m - a) * (1 - a * z) := by ring

end RoughAlgebra958

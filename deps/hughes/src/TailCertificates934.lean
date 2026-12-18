import Mathlib

namespace TailCert934

theorem exponent (z : Real) : (1 / 2 : Real) * (1 / (2 * z)) = 1 / (4 * z) := by
  simp only [one_div, mul_inv_rev]
  ring

theorem absorption_identity (m b z : Real) :
    m * (b + 1) * z ^ 2 - (b * (m * z) + m * z ^ 2) = m * b * z * (z - 1) := by
  ring

theorem absorption {m b z : Real} (hm : 0 <= m) (hb : 0 <= b) (hz : 1 <= z) :
    b * (m * z) + m * z ^ 2 <= m * (b + 1) * z ^ 2 := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg hm hb) (by linarith : 0 <= z))
    (by linarith : 0 <= z - 1)
  rw [<- absorption_identity] at h
  linarith

end TailCert934

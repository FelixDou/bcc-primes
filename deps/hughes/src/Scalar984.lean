import Mathlib
namespace CofScalar984
theorem error_exponent (A C2 : Real) : C2+4*A+23-3*(max C2 0+5*A+25)/3 <= -A-2 := by
  have cert : C2+4*A+23-3*(max C2 0+5*A+25)/3 = (C2-max C2 0)+(-A-2) := by ring
  have hm := le_max_left C2 0
  rw [cert]; linarith
theorem main_exponent (A b : Real) : 4*A+23+2*b+2-2*(b+(5*A+27)/2) = -A-2 := by ring
theorem correction_exponent (A b : Real) : 4*A+23+2*b+4-(2*b+5*A+29) = -A-2 := by ring
end CofScalar984

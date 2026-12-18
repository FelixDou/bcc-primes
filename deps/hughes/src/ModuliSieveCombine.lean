import Mathlib

namespace ModuliSieveCombine

theorem certificate (X V c R S T : Real) :
    c*S-X/2+c*T = c*(S-X*V/2+R) + c*(T-R) + X*(c*V-1)/2 := by
  ring

theorem combine (X V c R S T : Real)
    (hc : 0 <= c) (hX : 0 <= X) (hV : 1 <= c*V)
    (hlow : X*V/2-R <= S) (hR : R <= T) :
    X/2-c*T <= c*S := by
  have h1 := mul_nonneg hc (show 0 <= S-X*V/2+R by linarith)
  have h2 := mul_nonneg hc (sub_nonneg.mpr hR)
  have h3 := mul_nonneg hX (show 0 <= c*V-1 by linarith)
  have hid := certificate X V c R S T
  linarith

theorem sign_control : Not ((2:Real)*3-4/2+2*5 =
    2*(3-4*7/2+1)+2*(5-1)-4*(2*7-1)/2) := by norm_num

end ModuliSieveCombine

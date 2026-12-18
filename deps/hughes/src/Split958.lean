import CofPlan
import CofPins

namespace Split958
open CofPlan

theorem split (hid : CofPlan.RoughIdentity) (hsr : CofPins.SRPart)
    (hrz : CofPins.RZRough) : CofPlan.Split := by
  intro x κ g0 n hx hn
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hnx : x < (n : ℝ) := (Nat.floor_lt hx0.le).mp hn
  let Z := Rough.Zc x κ
  let s := ArcsAL.sPart Z n
  let r := ArcsAL.rPart Z n
  by_cases hs : (s : ℝ) ≤ x ^ (1 / 100 : ℝ)
  · have heq : (s : ℝ) * (r : ℝ) = (n : ℝ) := by
      exact_mod_cast (hsr Z n).1
    have hEU : x ^ (1 / 100 : ℝ) * x ^ (1 / 5 : ℝ) ≤ x := by
      rw [← Real.rpow_add hx0]
      calc
        x ^ ((1 / 100 : ℝ) + 1 / 5) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        _ = x := Real.rpow_one _
    have hr : x ^ (1 / 5 : ℝ) < (r : ℝ) := by
      by_contra h
      have hmul := mul_le_mul hs (le_of_not_gt h) (Nat.cast_nonneg r)
        (Real.rpow_nonneg hx0.le (1 / 100 : ℝ))
      linarith
    have hR : ArcsMS.RZ Z r = 1 := hrz Z n
    have h := hid.1 (x ^ (1 / 5 : ℝ)) Z r
    simp only [muLe, not_le.mpr hr, if_false, hR, mul_one, mul_zero, zero_sub] at h
    change mu r = -conv (conv (aU x κ) (aU x κ)) (ArcsMS.RZ Z) r +
      conv (bU x κ) (eR x κ) r at h
    have hc := congrArg (fun t : ℝ => (t : ℂ)) h
    push_cast at hc
    simp only [c1, c2, c3, show (ArcsAL.sPart (Rough.Zc x κ) n : ℝ) ≤
      x ^ (1 / 100 : ℝ) from hs, if_true]
    change g0 s * (mu r : ℂ) =
      -(g0 s * (conv (conv (aU x κ) (aU x κ)) (ArcsMS.RZ Z) r : ℂ)) +
        g0 s * (conv (bU x κ) (eR x κ) r : ℂ)
    rw [hc]
    ring
  · simp only [c1, c2, c3, show ¬ (ArcsAL.sPart (Rough.Zc x κ) n : ℝ) ≤
      x ^ (1 / 100 : ℝ) from hs, if_false, neg_zero, add_zero]

end Split958

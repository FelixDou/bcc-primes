import N579OldScale
namespace EndV579
open Finset
lemma scale_cap (t : ℕ) (ht : 10^30 ≤ t) :
    (2 : ℝ) ^ (2 * (t^2+3) * (∑ i : Fin 21, ve t i) + 2) ≤ Real.exp (vl t) := by
  have hs := (scale_bounds t ht).2.2.2.2.2.2
  have he : (((2*(t^2+3)*(∑ i : Fin 21,ve t i)+2 : ℕ) : ℝ)*Real.log 2) ≤ vl t := by
    convert hs using 1
    simp only [vw]
    rw [← Finset.sum_mul]
    push_cast
    ring
  calc
    _ = Real.exp ((((2*(t^2+3)*(∑ i : Fin 21,ve t i)+2 : ℕ) : ℝ)*Real.log 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (vl t) := Real.exp_le_exp.mpr he

lemma endpoint_budget (J E b : ℕ) (x Y : ℝ) (h : ℤ)
    (hx : 2 ≤ x) (hY : 0 ≤ Y) (hYb : Y ≤ (b : ℝ))
    (hb : (b : ℝ) ≤ (2 : ℝ)^(2*E))
    (hh : (h : ℝ) ≤ x+1)
    (hscale : (2 : ℝ)^(2*(J+3)*E+2) ≤ x) :
    (2 : ℝ)^(2*(J+1)*E+1)*Y*(((b : ℤ)*h-1 : ℤ) : ℝ) ≤ x^(2 : ℝ) := by
  have hn : 0 ≤ (2 : ℝ)^(2*(J+1)*E+1) := by positivity
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hu : (((b : ℤ)*h-1 : ℤ) : ℝ) ≤ (b : ℝ)*(x+1) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hh hb0]
  have hy2 : Y*(b : ℝ) ≤ (2 : ℝ)^(4*E) := by
    calc
      _ ≤ (b : ℝ)*(b : ℝ) := mul_le_mul_of_nonneg_right hYb hb0
      _ ≤ (2 : ℝ)^(2*E)*(2 : ℝ)^(2*E) := mul_le_mul hb hb hb0 (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hp : (2 : ℝ)^(2*(J+1)*E+1)*Y*(b : ℝ) ≤ x/2 := by
    calc
      _ = (2 : ℝ)^(2*(J+1)*E+1)*(Y*(b : ℝ)) := by ring
      _ ≤ (2 : ℝ)^(2*(J+1)*E+1)*(2 : ℝ)^(4*E) := mul_le_mul_of_nonneg_left hy2 hn
      _ = (2 : ℝ)^(2*(J+3)*E+1) := by rw [← pow_add]; congr 1; ring
      _ ≤ x/2 := by
        have hh' : (2 : ℝ)^(2*(J+3)*E+2) = (2 : ℝ)^(2*(J+3)*E+1)*2 := by
          rw [show 2*(J+3)*E+2 = (2*(J+3)*E+1)+1 by omega,pow_succ]
        rw [hh'] at hscale
        linarith
  rw [Real.rpow_two]
  calc
    _ ≤ (2 : ℝ)^(2*(J+1)*E+1)*Y*((b : ℝ)*(x+1)) :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg hn hY)
    _ = ((2 : ℝ)^(2*(J+1)*E+1)*Y*(b : ℝ))*(x+1) := by ring
    _ ≤ (x/2)*(x+1) := mul_le_mul_of_nonneg_right hp (by linarith)
    _ ≤ x^2 := by nlinarith
end EndV579

import Ls905Support
import Ls905Arithmetic

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1500000

lemma x_large (x : ℝ) (hx : Real.exp 2 ≤ x) : 1 ≤ x :=
  (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx

lemma log_large (x : ℝ) (hx : Real.exp 2 ≤ x) : 2 ≤ Real.log x := by
  calc 2 = Real.log (Real.exp 2) := (Real.log_exp _).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx

lemma log_theta (x θ : ℝ) (hx : Real.exp 2 ≤ x) (hθ : θ < 1) :
    Real.log x ^ θ ≤ Real.log x := by
  have hL := log_large x hx
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) hθ.le

lemma log_H (x cA : ℝ) (hx : Real.exp 2 ≤ x) (hc : 0 < cA)
    (H : ℕ) (hH : (H : ℝ) ≤ cA * x) :
    1 + Real.log ((H : ℝ) + 1) ≤ (cA + 2) * Real.log x := by
  have hx1 := x_large x hx
  have hxp : 0 < x := by linarith
  have hL := log_large x hx
  have hp : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have harg : (H : ℝ) + 1 ≤ (cA + 1) * x := by nlinarith
  have hlog := Real.log_le_log hp harg
  rw [Real.log_mul (by linarith : cA + 1 ≠ 0) hxp.ne'] at hlog
  have he := Real.log_le_sub_one_of_pos (by linarith : 0 < cA + 1)
  nlinarith

lemma log_Q (x : ℝ) (hx : Real.exp 2 ≤ x) (Q : ℕ)
    (hQ : (Q : ℝ) ≤ x ^ (9 / 20 : ℝ)) :
    1 + Real.log ((Q : ℝ) + 1) ≤ 3 * Real.log x := by
  have hx1 := x_large x hx
  have hL := log_large x hx
  have hpow : x ^ (9 / 20 : ℝ) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 20 : ℝ) ≤ 1)
  have hlog := Real.log_le_log (by positivity : 0 < (Q : ℝ) + 1)
    (show (Q : ℝ) + 1 ≤ 2 * x by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : x ≠ 0)] at hlog
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  nlinarith

lemma dyadic_count (K : ℕ) (x θ : ℝ) (hx : Real.exp 2 ≤ x) (hθ : θ < 1) :
    let m : ℕ := ⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ + 1
    Real.exp ((K : ℝ) * Real.log x ^ θ) < ((2 ^ m : ℕ) : ℝ) ∧
      (m : ℝ) ≤ ((K : ℝ) / Real.log 2 + 1) * Real.log x := by
  dsimp only
  have hL := log_large x hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ (K : ℝ) * Real.log x / Real.log 2 := by positivity
  have hf := Nat.lt_floor_add_one ((K : ℝ) * Real.log x / Real.log 2)
  have hfl := Nat.floor_le ht
  have he : (K : ℝ) * Real.log x <
      ((⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ hl2).mp hf
  have hθ' := mul_le_mul_of_nonneg_left (log_theta x θ hx hθ) (Nat.cast_nonneg K)
  constructor
  · calc
      Real.exp ((K : ℝ) * Real.log x ^ θ) ≤ Real.exp ((K : ℝ) * Real.log x) := Real.exp_le_exp.mpr hθ'
      _ < Real.exp (((⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ : ℝ) + 1) * Real.log 2) :=
        Real.exp_lt_exp.mpr he
      _ = _ := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        simpa only [Nat.cast_add, Nat.cast_one, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
          Real.exp_nat_mul (Real.log 2) (⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ + 1)
  · push_cast
    have heq : (K : ℝ) * Real.log x / Real.log 2 = ((K : ℝ) / Real.log 2) * Real.log x := by ring
    have hfl' : (⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ : ℝ) ≤
        ((K : ℝ) / Real.log 2) * Real.log x := hfl.trans_eq heq
    nlinarith

end
end Ls905

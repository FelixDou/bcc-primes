import MsChain
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics

lemma pow_mul (x a b : ℝ) (hx : 0 < x) : x ^ a * x ^ b = x ^ (a+b) :=
  (Real.rpow_add hx a b).symm

lemma denominator_bounds (L : ℝ) (hL : 3 ≤ L) :
    let D := 10.5 * Real.log 3 + 61.5 * (L + Real.log 3) ^ (2/3:ℝ) *
      Real.log (L + Real.log 3) ^ (1/3:ℝ)
    L ^ (2/3:ℝ) ≤ D ∧ D ≤ 300 * L ^ (5/6:ℝ) := by
  let z := L + Real.log 3
  have hL0 : 0 < L := by linarith
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl3u : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    norm_num at this ⊢; exact this
  have hz3 : 3 ≤ z := by dsimp [z]; linarith
  have hz0 : 0 < z := by linarith
  have hzL : L ≤ z := by dsimp [z]; linarith
  have hzu : z ≤ 2*L := by dsimp [z]; linarith
  have hw1 : 1 ≤ Real.log z := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ Real.log z := Real.log_le_log (Real.exp_pos _) (by
        have := Real.exp_one_lt_d9; linarith)
  have hw : Real.log z ≤ 2 * z ^ (1/2:ℝ) := by
    have := Real.log_le_rpow_div hz0.le (by norm_num : (0:ℝ)<1/2)
    linarith
  have htwo (r : ℝ) (hr : r ≤ 1) : (2:ℝ)^r ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hr
  have hw13 : Real.log z ^ (1/3:ℝ) ≤ 2 * z ^ (1/6:ℝ) := by
    calc
      _ ≤ (2*z^(1/2:ℝ))^(1/3:ℝ) :=
        Real.rpow_le_rpow (by linarith) hw (by norm_num)
      _ = (2:ℝ)^(1/3:ℝ) * z^(1/6:ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hz0.le]
        norm_num
      _ ≤ 2 * z^(1/6:ℝ) := mul_le_mul_of_nonneg_right (htwo _ (by norm_num)) (by positivity)
  have hz56 : z^(5/6:ℝ) ≤ 2*L^(5/6:ℝ) := by
    calc
      _ ≤ (2*L)^(5/6:ℝ) := Real.rpow_le_rpow hz0.le hzu (by norm_num)
      _ = (2:ℝ)^(5/6:ℝ)*L^(5/6:ℝ) := Real.mul_rpow (by norm_num) hL0.le
      _ ≤ 2*L^(5/6:ℝ) := mul_le_mul_of_nonneg_right (htwo _ (by norm_num)) (by positivity)
  have hp : z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ≤ 4*L^(5/6:ℝ) := by
    calc
      _ ≤ z^(2/3:ℝ)*(2*z^(1/6:ℝ)) := mul_le_mul_of_nonneg_left hw13 (by positivity)
      _ = 2*z^(5/6:ℝ) := by rw [show (5/6:ℝ)=2/3+1/6 by norm_num, Real.rpow_add hz0]; ring
      _ ≤ 4*L^(5/6:ℝ) := by linarith
  have hL56 : 1 ≤ L^(5/6:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  change L^(2/3:ℝ) ≤ 10.5*Real.log 3 + 61.5*z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ∧
    10.5*Real.log 3 + 61.5*z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ≤ 300*L^(5/6:ℝ)
  constructor
  · have hbase : L^(2/3:ℝ) ≤ z^(2/3:ℝ) := Real.rpow_le_rpow hL0.le hzL (by norm_num)
    have hw13l : 1 ≤ Real.log z^(1/3:ℝ) := Real.one_le_rpow hw1 (by norm_num)
    have hprod := mul_le_mul_of_nonneg_left hw13l (Real.rpow_nonneg hz0.le (2/3:ℝ))
    nlinarith [Real.rpow_nonneg hz0.le (2/3:ℝ)]
  · nlinarith

lemma log_power_eventually (b : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, b * Real.log L ≤ L^(1/6:ℝ)/1200 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/6)).bound
    (by positivity : (0:ℝ)<1/(1200*b))
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with L h hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) _)] at h
  have hb0 : b ≠ 0 := ne_of_gt hb
  calc
    b * Real.log L ≤ b * (1/(1200*b)*L^(1/6:ℝ)) := mul_le_mul_of_nonneg_left h hb.le
    _ = L^(1/6:ℝ)/1200 := by field_simp

lemma shifted_power_eventually (b : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop,
      (Real.exp L) ^ (sig1 1 (Real.exp L)) ≤ Real.exp L * L ^ (-b) := by
  filter_upwards [log_power_eventually b hb, eventually_ge_atTop (3:ℝ)] with L hsmall hL
  let D := 10.5 * Real.log 3 + 61.5 * (L+Real.log 3)^(2/3:ℝ)*Real.log (L+Real.log 3)^(1/3:ℝ)
  obtain ⟨hDl,hDu⟩ := denominator_bounds L hL
  change L^(2/3:ℝ) ≤ D at hDl
  change D ≤ 300*L^(5/6:ℝ) at hDu
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 _) hDl
  have hd : dlt 1 (Real.exp L) = 1/D := by
    simp only [dlt, Nat.cast_one, show (1:ℝ)+2=3 by norm_num,
      Real.log_mul (by norm_num : (3:ℝ)≠0) (ne_of_gt (Real.exp_pos L)), Real.log_exp]
    dsimp [D]; ring_nf
  have hsave : b*Real.log L ≤ L/(4*D) := by
    apply (le_div_iff₀ (by positivity : 0<4*D)).2
    calc
      b*Real.log L*(4*D) ≤ (L^(1/6:ℝ)/1200)*(4*(300*L^(5/6:ℝ))) := by
        gcongr
      _ = L := by
        rw [show (5/6:ℝ)=1-1/6 by norm_num, Real.rpow_sub hL0, Real.rpow_one]
        field_simp <;> ring
  rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp,
    Real.rpow_def_of_pos hL0, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [sig1]
  rw [hd]
  calc
    L * (1 - 1 / D / 4) = L - L/(4*D) := by ring
    _ ≤ L - b*Real.log L := by linarith
    _ = L + Real.log L * -b := by ring
end MuParams755

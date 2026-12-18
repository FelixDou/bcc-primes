import MsChain
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics

lemma log_small (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L^r := by
  have H := (isLittleO_log_rpow_atTop hr).bound hc
  filter_upwards [H, eventually_ge_atTop (1:ℝ)] with L h hL
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) _)] using h

lemma denominator (A L : ℝ) (q : ℕ) (hA : 0 ≤ A) (hL : 3 ≤ L)
    (hq : 1 ≤ q) (hqL : (q:ℝ) ≤ L^A) :
    let D := 10.5*Real.log ((q:ℝ)+2) +
      61.5*(L+Real.log 3)^(2/3:ℝ)*Real.log (L+Real.log 3)^(1/3:ℝ)
    1 ≤ D ∧ D ≤ 300*(A+1)*L^(5/6:ℝ) := by
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
    norm_num at H ⊢
    exact H
  have hlog3p : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  let z := L + Real.log 3
  have hzp : 0 < z := by dsimp [z]; linarith
  have hz3 : 3 ≤ z := by dsimp [z]; linarith
  have hzupper : z ≤ 2*L := by dsimp [z]; linarith
  have hlogzp : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hQlower : 1 ≤ Real.log ((q:ℝ)+2) := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((q:ℝ)+2) := Real.log_le_log (Real.exp_pos _) (by
        have := Real.exp_one_lt_d9; linarith)
  have hQupper : Real.log ((q:ℝ)+2) ≤ 2 + A*Real.log L := by
    have hqlog := Real.log_le_log hqp hqL
    rw [Real.log_rpow hLp] at hqlog
    calc
      Real.log ((q:ℝ)+2) ≤ Real.log (3*(q:ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 3 + Real.log (q:ℝ) := Real.log_mul (by norm_num) hqp.ne'
      _ ≤ 2 + A*Real.log L := by linarith
  have half_log (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2*x^(1/2:ℝ) := by
    have := Real.log_le_rpow_div hx.le (show (0:ℝ)<1/2 by norm_num)
    linarith
  have htwo (r : ℝ) (hr : r ≤ 1) : (2:ℝ)^r ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) hr
  have hprod : z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ≤ 4*L^(5/6:ℝ) := by
    calc
      _ ≤ z^(2/3:ℝ)*(2*z^(1/2:ℝ))^(1/3:ℝ) := by
        gcongr
        exact half_log z hzp
      _ = (2:ℝ)^(1/3:ℝ)*z^(5/6:ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hzp.le]
        rw [show (1/2:ℝ)*(1/3)=1/6 by norm_num]
        rw [show (5/6:ℝ)=2/3+1/6 by norm_num, Real.rpow_add hzp]
        ring
      _ ≤ 2*(2*L)^(5/6:ℝ) := by gcongr; exact htwo _ (by norm_num)
      _ = 2*((2:ℝ)^(5/6:ℝ)*L^(5/6:ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hLp.le]
      _ ≤ 4*L^(5/6:ℝ) := by
        have := htwo (5/6) (by norm_num)
        nlinarith [Real.rpow_pos_of_pos hLp (5/6:ℝ)]
  have hpow1 : 1 ≤ L^(5/6:ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hlogs : Real.log L ≤ 2*L^(5/6:ℝ) := by
    calc
      _ ≤ 2*L^(1/2:ℝ) := half_log L hLp
      _ ≤ 2*L^(5/6:ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1/2:ℝ)≤5/6)) (by norm_num)
  have hQfinal : Real.log ((q:ℝ)+2) ≤ (2+2*A)*L^(5/6:ℝ) := by
    have := mul_le_mul_of_nonneg_left hlogs hA
    nlinarith
  dsimp only
  change 1 ≤ 10.5*Real.log ((q:ℝ)+2)+61.5*z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ∧
    10.5*Real.log ((q:ℝ)+2)+61.5*z^(2/3:ℝ)*Real.log z^(1/3:ℝ) ≤ _
  constructor
  · have hp : 0 ≤ z^(2/3:ℝ)*Real.log z^(1/3:ℝ) := by positivity
    nlinarith
  · have hAP : 0 ≤ A*L^(5/6:ℝ) := by positivity
    nlinarith

lemma log_y_bounds (a L y : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hL : 3 ≤ L) (haL : 4 ≤ a*L)
    (hylo : (Real.exp L)^a/2 ≤ y) (hyhi : y ≤ 2*(Real.exp L)^a) :
    0 < y ∧ 1 ≤ Real.log y ∧ a*L/2 ≤ Real.log y ∧ Real.log y ≤ 2*L := by
  have hxp : 0 < (Real.exp L)^a := Real.rpow_pos_of_pos (Real.exp_pos L) _
  have hyp : 0 < y := lt_of_lt_of_le (by positivity) hylo
  have hl2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at H ⊢
    exact H
  have hlo := Real.log_le_log (show 0 < (Real.exp L)^a/2 by positivity) hylo
  rw [Real.log_div (ne_of_gt hxp) (by norm_num), Real.log_rpow (Real.exp_pos L),
    Real.log_exp] at hlo
  have hhi := Real.log_le_log hyp hyhi
  rw [Real.log_mul (by norm_num) hxp.ne', Real.log_rpow (Real.exp_pos L),
    Real.log_exp] at hhi
  have haLu : a*L ≤ L := by nlinarith
  exact ⟨hyp, by linarith, by linarith, by linarith⟩

lemma uniform_saving (A a b : ℝ) (hA : 0 < A) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L^A →
      ∀ y : ℝ, (Real.exp L)^a/2 ≤ y → y ≤ 2*(Real.exp L)^a →
        3/4 ≤ sig1 q (Real.exp L) ∧ sig1 q (Real.exp L) < 1 ∧
        y^(sig1 q (Real.exp L)) ≤ y*L^(-b) := by
  let M := 300*(A+1)
  have hMp : 0 < M := by dsimp [M]; positivity
  have hs := log_small (1/6) (a/(8*M*b)) (by norm_num) (by positivity)
  filter_upwards [hs, eventually_ge_atTop (3:ℝ), eventually_ge_atTop (4/a)]
    with L hlog hL haL
  intro q hq hqL y hylo hyhi
  have hLp : 0 < L := by linarith
  have haL' : 4 ≤ a*L := by
    have := (div_le_iff₀ ha).mp haL
    nlinarith
  obtain ⟨hyp, hly1, hlylo, hlyhi⟩ := log_y_bounds a L y ha ha1 hL haL' hylo hyhi
  let D := 10.5*Real.log ((q:ℝ)+2)+
    61.5*(L+Real.log 3)^(2/3:ℝ)*Real.log (L+Real.log 3)^(1/3:ℝ)
  obtain ⟨hD1,hDup⟩ := denominator A L q hA.le hL hq hqL
  change 1 ≤ D at hD1
  change D ≤ M*L^(5/6:ℝ) at hDup
  have hDp : 0 < D := by linarith
  have hd : dlt q (Real.exp L) = 1/D := by
    dsimp [dlt, D]
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp]
    ring
  have hdpos : 0 < dlt q (Real.exp L) := by rw [hd]; positivity
  have hd1 : dlt q (Real.exp L) ≤ 1 := by
    rw [hd]; exact (div_le_iff₀ hDp).2 (by simpa using hD1)
  refine ⟨by dsimp [sig1]; linarith, by dsimp [sig1]; linarith, ?_⟩
  have hsave : b*Real.log L ≤ Real.log y/(4*D) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*D)).2
    calc
      b*Real.log L*(4*D) ≤ b*(a/(8*M*b)*L^(1/6:ℝ))*(4*(M*L^(5/6:ℝ))) := by
        gcongr
      _ = a*L/2 := by
        rw [show (5/6:ℝ)=1-1/6 by norm_num, Real.rpow_sub hLp, Real.rpow_one]
        field_simp <;> ring
      _ ≤ Real.log y := hlylo
  rw [Real.rpow_def_of_pos hyp, Real.rpow_def_of_pos hLp,
    ← Real.exp_log hyp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  dsimp [sig1]
  rw [hd]
  calc
    Real.log y * (1-1/D/4) = Real.log y - Real.log y/(4*D) := by ring
    _ ≤ Real.log y - b*Real.log L := by linarith
    _ = Real.log y + Real.log L * -b := by ring
end ArcsMSParams758

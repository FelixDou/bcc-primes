import Params758Error
namespace ArcsMSParams758
open ArcsMSCore ArcsMSChain Filter Asymptotics

/-- The exact frozen bookkeeping statement at the line-867 parameters. -/
theorem main : ParamsMS := by
  intro A a C1 C hA ha ha1 hC1 hC
  let K := 290+(16*Real.pi+192)*C
  have hb : 0 < 2*A+C1 := by linarith
  have ht := (isLittleO_rpow_exp_atTop (2*A+C1+1)).bound (show (0:ℝ)<1 by norm_num)
  have hg := log_small 1 (a/(2*A)) (by norm_num) (by positivity)
  have ev : ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ L^A →
      ∀ y : ℝ, (Real.exp L)^a/2 ≤ y → y ≤ 2*(Real.exp L)^a →
      3 ≤ Real.exp L ∧ 2 ≤ (Real.exp L)^a ∧ 1 ≤ y ∧
      0 < hp A (Real.exp L) ∧ hp A (Real.exp L) ≤ 1 ∧
      0 < Tp A C1 (Real.exp L) ∧ Tp A C1 (Real.exp L) ≤ Real.exp L ∧
      Tp A C1 (Real.exp L)+11 ≤ T1p A C1 (Real.exp L) ∧
      1 < alp y ∧ alp y ≤ 2 ∧
      3/4 ≤ sig1 q (Real.exp L) ∧ sig1 q (Real.exp L) < 1 ∧
      err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp y)
        (sig1 q (Real.exp L)) (C*L^C1) y ≤ K*y*L^(-A) := by
    filter_upwards [ht, hg, uniform_saving A a (2*A+C1) hA ha ha1 hb,
      eventually_ge_atTop (12:ℝ), eventually_ge_atTop (4/a)]
      with L hT hg hsave hL haL
    intro q hq hqL y hylo hyhi
    have hL3 : 3 ≤ L := by linarith
    have hLp : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have haL' : 4 ≤ a*L := by
      have := (div_le_iff₀ ha).mp haL
      nlinarith
    obtain ⟨hyp, hly1, hlylo, hlyhi⟩ := log_y_bounds a L y ha ha1 hL3 haL' hylo hyhi
    have hlyp : 0 < Real.log y := by linarith
    obtain ⟨hs,hs1,hshift⟩ := hsave q hq hqL y hylo hyhi
    have hT' : L^(2*A+C1+1) ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hLp _), one_mul] using hT
    have hAlog : A*Real.log L ≤ a*L/2 := by
      rw [Real.rpow_one] at hg
      calc
        A*Real.log L ≤ A*(a/(2*A)*L) := mul_le_mul_of_nonneg_left hg hA.le
        _ = a*L/2 := by field_simp <;> ring
    have hl2 : Real.log 2 ≤ 1 := by
      have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      norm_num at H ⊢
      exact H
    have hbig : L^A ≤ (Real.exp L)^a/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
      have H : Real.log L*A+Real.log 2 ≤ L*a := by nlinarith
      have Hexp := Real.exp_le_exp.mpr H
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)] at Hexp
      simpa only [Real.rpow_def_of_pos hLp, Real.rpow_def_of_pos (Real.exp_pos L),
        Real.log_exp] using Hexp
    have hXpow : 2 ≤ (Real.exp L)^a := by
      rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]
      have := Real.add_one_le_exp (L*a)
      nlinarith
    have hTone : 1 ≤ Tp A C1 (Real.exp L) := by
      simpa only [Tp,Real.log_exp] using Real.one_le_rpow hL1 (by linarith : 0 ≤ 2*A+C1+1)
    have hheight : Tp A C1 (Real.exp L)+11 ≤ T1p A C1 (Real.exp L) := by
      have hEq : T1p A C1 (Real.exp L) = Tp A C1 (Real.exp L)*L := by
        simp only [Tp,T1p,Real.log_exp]
        rw [show 2*A+C1+2=(2*A+C1+1)+1 by ring, Real.rpow_add hLp, Real.rpow_one]
      rw [hEq]
      nlinarith
    have ha1' : 1 < alp y := by
      have : 0 < 1/Real.log y := by positivity
      dsimp [alp]; linarith
    have ha2' : alp y ≤ 2 := by
      have : 1/Real.log y ≤ 1 := (div_le_iff₀ hlyp).2 (by simpa using hly1)
      dsimp [alp]; linarith
    refine ⟨?_, hXpow, ?_, ?_, ?_, ?_, ?_, hheight, ha1', ha2', hs, hs1, ?_⟩
    · have := Real.add_one_le_exp L; linarith
    · linarith
    · simpa only [hp,Real.log_exp] using Real.rpow_pos_of_pos hLp (-A)
    · simpa only [hp,Real.log_exp] using
        Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith : -A ≤ 0)
    · simpa only [Tp,Real.log_exp] using Real.rpow_pos_of_pos hLp (2*A+C1+1)
    · simpa only [Tp,Real.log_exp] using hT'
    · simpa only [hp,Tp,Real.log_exp] using
        error_estimate A C1 C L y (sig1 q (Real.exp L)) hA hC1 hC hL3 hyp hly1 hlyhi
          (hbig.trans hylo) hs hs1 hshift
  obtain ⟨L0, HL⟩ := eventually_atTop.mp ev
  refine ⟨K, Real.exp L0, ?_⟩
  intro X hX q hq hqL y hylo hyhi
  have hXp : 0 < X := (Real.exp_pos L0).trans_le hX
  have hlog : L0 ≤ Real.log X := by
    calc
      L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos L0) hX
  have H := HL (Real.log X) hlog q hq hqL y
  simpa only [Real.exp_log hXp] using H (by simpa only [Real.exp_log hXp] using hylo)
    (by simpa only [Real.exp_log hXp] using hyhi)

end ArcsMSParams758

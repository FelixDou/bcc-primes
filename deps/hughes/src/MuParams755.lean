import MuParamsError755
namespace MuParams755
open ArcsMSCore ArcsMSChain Filter Asymptotics

/-- Line 867 at q=1: every conjunct of the frozen ParamsMu. -/
theorem main : ParamsMu := by
  intro A C1 C δ0 C0 hA hC1 hC hδ hC0
  have hb : 0 < 2*A+C1+1 := by linarith
  have hT := (isLittleO_rpow_exp_atTop (2*A+C1+1)).bound (by norm_num : (0:ℝ)<1)
  have hh := (isLittleO_rpow_exp_atTop A).bound (by norm_num : (0:ℝ)<1)
  have hδlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).eventually_ge_atTop
    (1/(4*δ0))
  have hev : ∀ᶠ L : ℝ in atTop,
      3 ≤ Real.exp L ∧ 1 ≤ Real.log (Real.exp L)^A ∧
      0 < hp A (Real.exp L) ∧ hp A (Real.exp L) ≤ 1 ∧
      0 < Tp A C1 (Real.exp L) ∧ Tp A C1 (Real.exp L) ≤ Real.exp L ∧
      1 < alp (Real.exp L) ∧ alp (Real.exp L) ≤ 2 ∧
      3/4 ≤ sig1 1 (Real.exp L) ∧ 1-δ0 ≤ sig1 1 (Real.exp L) ∧ sig1 1 (Real.exp L) < 1 ∧
      err (hp A (Real.exp L)) (Tp A C1 (Real.exp L)) (alp (Real.exp L))
        (sig1 1 (Real.exp L)) (max C0 (C*Real.log (Real.exp L)^C1)) (Real.exp L) ≤
        (194+(16*Real.pi+192)*(C+C0))*Real.exp L*Real.log (Real.exp L)^(-A) := by
    filter_upwards [hT, hh, hδlarge, shifted_power_eventually (2*A+C1+1) hb,
      eventually_ge_atTop (3:ℝ)] with L hT hh hδlarge hsave hL
    have hL0 : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hT' : L^(2*A+C1+1) ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] using hT
    have hh' : L^A ≤ Real.exp L := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] using hh
    let D := 10.5*Real.log 3+61.5*(L+Real.log 3)^(2/3:ℝ)*Real.log (L+Real.log 3)^(1/3:ℝ)
    have hDl : L^(2/3:ℝ) ≤ D := (denominator_bounds L hL).1
    have hD1 : 1 ≤ D := (Real.one_le_rpow hL1 (by norm_num)).trans hDl
    have hD0 : 0 < D := by linarith
    have hd : dlt 1 (Real.exp L) = 1/D := by
      simp only [dlt, Nat.cast_one, show (1:ℝ)+2=3 by norm_num,
        Real.log_mul (by norm_num : (3:ℝ)≠0) (ne_of_gt (Real.exp_pos L)), Real.log_exp]
      dsimp [D]; ring
    have hdpos : 0 < dlt 1 (Real.exp L) := by rw [hd]; positivity
    have hd1 : dlt 1 (Real.exp L) ≤ 1 := by
      rw [hd]; exact (div_le_iff₀ hD0).2 (by simpa using hD1)
    have hdd : dlt 1 (Real.exp L)/4 ≤ δ0 := by
      rw [hd]
      have hbd : 1/(4*δ0) ≤ D := hδlarge.trans hDl
      have hprod := (div_le_iff₀ (by positivity : 0<4*δ0)).mp hbd
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).2
      apply (div_le_iff₀ hD0).2
      nlinarith
    have hs : 3/4 ≤ sig1 1 (Real.exp L) := by dsimp [sig1]; linarith
    have hsδ : 1-δ0 ≤ sig1 1 (Real.exp L) := by dsimp [sig1]; linarith
    have hs1 : sig1 1 (Real.exp L) < 1 := by dsimp [sig1]; linarith
    have ha1 : 1 < alp (Real.exp L) := by
      simp only [alp,Real.log_exp]
      have : 0 < 1/L := by positivity
      linarith
    have ha2 : alp (Real.exp L) ≤ 2 := by
      simp only [alp,Real.log_exp]
      have hd : 1/L ≤ 1 := (div_le_iff₀ hL0).2 (by simpa using hL1)
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ha1, ha2, hs, hsδ, hs1,
      error_bound A C1 C C0 L hA hC1 hC hC0 hL hh' hs hs1 hsave⟩
    · have := Real.add_one_le_exp L; linarith
    · simpa only [Real.log_exp] using Real.one_le_rpow hL1 hA.le
    · simpa only [hp,Real.log_exp] using Real.rpow_pos_of_pos hL0 (-A)
    · simpa only [hp,Real.log_exp] using Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith : -A≤0)
    · simpa only [Tp,Real.log_exp] using Real.rpow_pos_of_pos hL0 (2*A+C1+1)
    · simpa only [Tp,Real.log_exp] using hT'
  obtain ⟨L0,HL⟩ := eventually_atTop.mp hev
  refine ⟨194+(16*Real.pi+192)*(C+C0), Real.exp L0, ?_⟩
  intro X hX
  have hx0 : 0 < X := (Real.exp_pos L0).trans_le hX
  have hlog : L0 ≤ Real.log X := by
    calc
      L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos L0) hX
  simpa only [Real.exp_log hx0] using HL (Real.log X) hlog
end MuParams755

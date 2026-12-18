import HeadGcdScalar642
import HeadGcdBands642
import HeadGcdLocal642

namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd EngineHead
open scoped BigOperators
noncomputable section

theorem main (hPB : EngineHeadPlan.PairBound) (hPC : EngineHeadPlan.PairCount) :
    EngineHeadPlan.GcdBound := by
  classical
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ
    _hsmooth _hcompact hψbound hψcut hplateau hν hc hκ hθ hθκ hE hA _hKsum hflat hcY hcθ hv0
  have hA0 : 0 ≤ A0 := by linarith
  have hC : 1 ≤ Cflat := by
    have hKr : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
    linarith
  have hθhalf : θ ≤ 1 / 2 := by linarith
  have hψm : 1 ≤ ψm := by
    have hh := hψbound 0
    rw [hplateau 0 (by norm_num)] at hh
    simpa only [abs_one] using hh
  have hT : 0 ≤ T0 := by
    by_contra ht
    have hh := hψcut 0 (by simpa only [abs_zero] using lt_of_not_ge ht)
    rw [hplateau 0 (by norm_num)] at hh
    norm_num at hh
  let q : ℝ := |(ν : ℝ)|
  let B0 : ℝ := 120 + 16 * ψm * (2 * T0 * q + 1)
  have hq : 0 ≤ q := abs_nonneg _
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  refine ⟨5488 * ηm ^ 2 * B0 * (K0 : ℝ) / v0, Real.exp (2 + 3 * q + 144 * cθ ^ 2), ?_⟩
  intro x hx X hX k M N Sa Sb ξ α β hRoot _hJ hV hM hN hMN hξ hαsupp hαnorm hβsupp hβnorm
  let L : ℝ := Real.log x
  let f : ℝ := BFirst K0 hK0 X hX
  have hY : 1 ≤ k.Y := hRoot.1.2.2.2.2.1
  have hY0 : 0 < k.Y := by linarith
  have hsize := size_bounds q cθ θ x M N k.Y hq hcθ hθhalf hx hY0 hRoot.2.2.1 hM hN hMN
  obtain ⟨hL, hM0, hN0, hqMN, hY4, hlogMN, hcube⟩ := hsize
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hLlow : 2 + 3 * q + 144 * cθ ^ 2 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hqL : q < L := by nlinarith [sq_nonneg cθ]
  have hband := bands_info hRoot.1 hc hL hC
  have hf : 0 < f := Real.exp_pos _
  have hgcd : ∀ a : Tup X, Int.gcd (aval a : ℤ) ν = 1 := by
    apply tuple_coprime ν hν
    intro i p hp
    exact hqL.trans_le hband.2.1 |>.trans (hband.2.2 i p hp)
  have hcoll := collision_bound X f v0 hf hv0 hV hband.1 hband.2.2
  have hcount : (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((badPairs X k.Y).card : ℝ) ≤
      16 * k.Y ^ 2 * (K0 : ℝ) / (v0 * f) := by
    calc
      _ ≤ 16 * k.Y ^ 2 * ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
          (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j) := (hPC X k.Y hY0.le).2
      _ ≤ 16 * k.Y ^ 2 * ((X.K : ℝ) / (v0 * f)) :=
        mul_le_mul_of_nonneg_left hcoll (by positivity)
      _ = _ := by rw [hX]; ring
  let R : ℝ := 343 * B0 * (Sa * Sb) ^ 2 * (M * N / k.Y) * L ^ (3 * A0 + 3)
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hbox : ∀ a b : Tup X,
      k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) ≠ 0 →
      ‖boxSum k L A0 ν M N α β (aval a) (aval b)‖ ≤ R := by
    intro a b he
    have ha := eta_support k hY0 hRoot.2.2.2.2.2.1 (aval a) (left_ne_zero_of_mul he)
    have hb := eta_support k hY0 hRoot.2.2.2.2.2.1 (aval b) (right_ne_zero_of_mul he)
    have habs : boxAbs k L A0 ν M N α β (aval a) (aval b) ≤
        (Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
          (120 + 16 * ψm * (2 * T0 * q + 1) * L ^ (3 * A0)) := by
      apply hPB k L A0 ψm T0 ν M N Sa Sb α β (aval a) (aval b)
        hν hL0.le hY hT
      · simpa only [hRoot.2.2.2.2.2.2] using hψbound
      · simpa only [hRoot.2.2.2.2.2.2] using hψcut
      · exact hM0
      · exact hN0
      · exact hqMN
      · exact hY4
      · exact hαsupp
      · exact hαnorm
      · intro s hs
        exact ⟨(hβsupp s hs).1, (hβsupp s hs).2.1⟩
      · exact hβnorm
      · exact ha.1
      · exact ha.2
      · exact hb.1
      · exact hb.2
      · exact hgcd a
      · exact hgcd b
    exact (norm_box_le k L A0 ν M N α β (aval a) (aval b)).trans
      (habs.trans (envelope_bound L A0 ψm T0 q M N k.Y Sa Sb hL hA0 (by linarith)
        hT hq hM0.le hN0.le hY0 hlogMN hcube))
  have hn := normalized_bound X k L A0 ν M N ηm R ξ α β hY0 hR0 hξ
    hRoot.2.2.2.2.1 hRoot.2.2.2.2.2.1 hbox
  calc
    ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖ ≤
        (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((badPairs X k.Y).card : ℝ) * ηm ^ 2 * R := hn
    _ ≤ (16 * k.Y ^ 2 * (K0 : ℝ) / (v0 * f)) * ηm ^ 2 * R := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) hR0
    _ = (5488 * ηm ^ 2 * B0 * (K0 : ℝ) / v0) * (k.Y * M * N) * (Sa * Sb) ^ 2 *
        Real.log x ^ (3 * A0 + 3) * (BFirst K0 hK0 X hX)⁻¹ := by
      dsimp [R, L, f]
      field_simp
      <;> ring

end
end HeadGcd642

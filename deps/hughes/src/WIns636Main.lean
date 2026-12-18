import WIns636B

/-!
# WIns (the paper lines 1031-1035) from PairBound and PairCount: proof of the frozen
`EngineHeadPlan.WIns`

Fresh namespace `WIns636`; the frozen file `HeadPlan602` is imported (through `WIns636A`, `WIns636B`) by
name, and nothing it defines is restated. The frozen `EngineHeadPlan.PairBound` and
`EngineHeadPlan.PairCount` are hypotheses of the theorem, in this order
(`pg lean n69 --uses n66 --uses n70`). `WIn` is the antecedent of `WIns` itself.

Constants, chosen after all fixed parameters and before all varying data:
`P0 = 120 + 16 ψm (2 T0 |ν| + 1)`, `C = 10976 K0 ηm² P0 / v0`, `x0 = exp(1 + 3|ν| + 144 cθ²)`.
For `x ≥ x0` and `L = log x`:
* `L ≥ 1 + 3|ν|`, `M, N > 0`, `L/3 ≤ log MN ≤ 2L`, `|ν| < MN`, `Y⁴ ≤ MN` (`regime`).
* band primes are `≥ f = BFirst` and `> L > |ν|` (`band_facts`), so `gcd(a, ν) = 1` (`gcd_aval`).
* `WIn` with `J ≤ L`, `J² ≤ L` (`jbound`): `0 ≤ 1 - w ≤ W = 2 K0 L / (f v0)` (`weight_le`).
* For coprime `a, b`: `Dprim = 0` unless `η(a/Y) η(b/Y) ≠ 0`, and then `Y ≤ a, b ≤ 4Y` and
 `‖Dprim‖ ≤ ηm² B` (`dprim_le`, `PairBound`),
 `B = (Sa Sb)² (MN/Y) (5 + log MN)³ (120 + 16 ψm (2T0|ν|+1) L^{3A0})`.
* The sum is at most `16 Y² W ηm² B` (`sum_le`, `PairCount (i)`); `B ≤ (Sa Sb)² (MN/Y) 343 L³ P0 L^{3A0}`
 (`bnd_le`), and `16 Y² W ηm² (Sa Sb)² (MN/Y) 343 L³ P0 L^{3A0} = C (Y M N) (Sa Sb)² L^{3A0+4} / f`
 (`final_eq`).
-/

namespace WIns636

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

open Classical in
/-- The frozen `EngineHeadPlan.WIns`, from the frozen `PairBound` and `PairCount`. -/
theorem main (hPB : EngineHeadPlan.PairBound) (hPC : EngineHeadPlan.PairCount) :
    EngineHeadPlan.WIns := by
  intro hW ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ _hsm _hcs hψm hψT hψ4 hν hc hκ hθ hθκ
    hE0 hA0 _hKE hCf _hcY _hcθ hv0
  -- fixed-parameter facts
  have hT0 : 0 ≤ T0 := by
    by_contra h
    have h1 : ψ 0 = 0 := hψT 0 (by rw [abs_zero]; linarith)
    have h2 : ψ 0 = 1 := hψ4 0 (by rw [abs_zero]; norm_num)
    rw [h1] at h2
    exact zero_ne_one h2
  have hψm0 : 0 ≤ ψm := le_trans (abs_nonneg _) (hψm 0)
  have hνabs : 0 ≤ |(ν : ℝ)| := abs_nonneg _
  have hK0r : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
  have hCf1 : 1 ≤ Cflat := by linarith
  have hθ2 : θ + θ ≤ 1 := by linarith
  have hκ2 : κ + κ ≤ 1 := by linarith
  have hA00 : 0 ≤ A0 := by linarith
  refine ⟨10976 * K0 * ηm ^ 2 * (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1)) / v0,
    Real.exp (1 + 3 * |(ν : ℝ)| + 144 * cθ ^ 2), ?_⟩
  intro x hx X hX k M N Sa Sb σ α β hR _hJ hV hM hN hMN hσ hα hSa hβ hSb
  obtain ⟨hBH, _hcw, hlogY, _hcmp, hηm, hηs, hψeq⟩ := hR
  obtain ⟨hband, hsp, hflat, hJL, hY1, _hfY⟩ := hBH
  obtain ⟨hL, hM0, hN0, hlo, hhi, hνMN, hY4⟩ := regime ν θ cθ x M N k.Y hθ2 hx hM hN hMN hY1 hlogY
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hY0 : 0 < k.Y := by linarith
  have hηm0 : 0 ≤ ηm := le_trans (abs_nonneg _) (hηm 0)
  have hf0 : 0 < BFirst K0 hK0 X hX := Real.exp_pos _
  obtain ⟨hPf, hPL⟩ := band_facts K0 hK0 c Cflat (Real.log x) X hX hc hCf1 hL1 hband hsp hflat
  have hPν : ∀ i : Fin X.K, ∀ p ∈ P X i, |(ν : ℝ)| < (p : ℝ) := fun i p hp => by
    have := hPL i p hp
    linarith
  obtain ⟨hJ1, hJ2⟩ := jbound (X.J : ℝ) (Real.log x) κ (Nat.cast_nonneg _) hJL hL1 hκ2 hκ
  have hw := weight_le hW K0 hK0 X hX v0 (Real.log x) hv0 hV hPf hJ1 hJ2
  have hW0 : 0 ≤ 2 * K0 * Real.log x / (BFirst K0 hK0 X hX * v0) := by
    have h1 : 0 ≤ 2 * (K0 : ℝ) * Real.log x := by positivity
    exact div_nonneg h1 (mul_pos hf0 hv0).le
  have hMNY : 0 ≤ M * N / k.Y := div_nonneg (mul_pos hM0 hN0).le hY0.le
  have hlo' : 0 ≤ Real.log (M * N) := by linarith
  -- the `PairBound` right side and its comparison
  have hB := bnd_le Sa Sb M N k.Y (Real.log x) A0 ψm T0 |(ν : ℝ)| hMNY hL1 hlo' hhi hA00 hψm0 hT0
    hνabs
  have hBnd0 : 0 ≤ (Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
      (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0)) := by
    have hLA : 0 ≤ Real.log x ^ (3 * A0) := Real.rpow_nonneg hL0.le _
    have h5 : 0 ≤ 5 + Real.log (M * N) := by linarith
    have hP1 : 0 ≤ 120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0) := by
      have h1 : 0 ≤ 2 * T0 * |(ν : ℝ)| + 1 := by
        have := mul_nonneg hT0 hνabs
        linarith
      have h2 : 0 ≤ 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0) :=
        mul_nonneg (mul_nonneg (by linarith) h1) hLA
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hMNY) (pow_nonneg h5 3)) hP1
  -- per pair
  have hpair : ∀ a b : Tup X,
      ‖(if Nat.Coprime (aval a) (aval b) then
          sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * ((1 - wAB X a b : ℝ) : ℂ) *
            Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)
        else 0)‖ ≤
        (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then
          2 * K0 * Real.log x / (BFirst K0 hK0 X hX * v0) *
            (ηm ^ 2 * ((Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
              (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0))))
        else 0) := by
    intro a b
    have hc0 : 0 ≤ 2 * K0 * Real.log x / (BFirst K0 hK0 X hX * v0) *
        (ηm ^ 2 * ((Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
          (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0)))) :=
      mul_nonneg hW0 (mul_nonneg (sq_nonneg _) hBnd0)
    by_cases hab : Nat.Coprime (aval a) (aval b)
    · rw [ite_eq_left hab]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_sig σ hσ, norm_sig σ hσ,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw a b).1, one_mul, one_mul]
      by_cases hE : k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) = 0
      · have hD : Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b) = 0 := by
          unfold Dprim
          rw [hE]
          simp
        rw [hD, norm_zero, mul_zero]
        split_ifs
        · exact hc0
        · exact le_refl 0
      · have ha := supp_bounds k.η k.Y (aval a : ℝ) hY0 hηs (left_ne_zero_of_mul hE)
        have hb := supp_bounds k.η k.Y (aval b : ℝ) hY0 hηs (right_ne_zero_of_mul hE)
        rw [ite_eq_left ⟨ha.2, hb.2⟩]
        have hD := dprim_le k (Real.log x) A0 ν α β M N ηm (aval a) (aval b) hab hηm
        have hPBab := hPB k (Real.log x) A0 ψm T0 ν M N Sa Sb α β (aval a) (aval b) hν hL0.le
          hY1 hT0 (by intro u; rw [hψeq]; exact hψm u) (by intro u hu; rw [hψeq]; exact hψT u hu)
          hM0 hN0 hνMN hY4 hα hSa (fun s hs => ⟨(hβ s hs).1, (hβ s hs).2.1⟩) hSb
          ha.1 ha.2 hb.1 hb.2 (gcd_aval X a ν hν (fun i => hPν i _ (a i).2))
          (gcd_aval X b ν hν (fun i => hPν i _ (b i).2))
        have h1 : ‖Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)‖ ≤
            ηm ^ 2 * ((Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
              (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0))) :=
          le_trans hD (mul_le_mul_of_nonneg_left hPBab (sq_nonneg _))
        exact mul_le_mul (hw a b).2 h1 (norm_nonneg _) hW0
    · rw [ite_eq_right hab, norm_zero]
      split_ifs
      · exact hc0
      · exact le_refl 0
  -- the sum
  have hVpos : ∀ i : Fin X.K, 0 < Vb X i := fun i => lt_of_lt_of_le hv0 (hV i)
  have hS := sum_le hPC X k.Y _ hY0.le
    (mul_nonneg hW0 (mul_nonneg (sq_nonneg _) hBnd0)) hVpos _ hpair
  refine le_trans hS ?_
  rw [← final_eq K0 ηm (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1)) v0 k.Y M N Sa Sb (Real.log x) A0
    (BFirst K0 hK0 X hX) hY0 hL0 hf0 hv0]
  have hY2 : 0 ≤ 16 * k.Y ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) hW0) hY2

end WIns636

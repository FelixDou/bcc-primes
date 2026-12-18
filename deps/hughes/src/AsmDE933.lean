import RoughPlan

/-!
# AsmD (n41) and AsmE (n42) from ConvId (n27), UMass (n29), Tail (n38) and UProdTrunc (n40)

Fresh namespace `AsmDE933`. Imports the frozen `RoughPlan` (which imports `RoughDefs`, `MsDefs`) and restates
none of their definitions. The two theorems are

* `AsmDE933.asmD_of : RoughPlan.ConvId → RoughPlan.UMass → RoughPlan.Tail → RoughPlan.AsmD`
* `AsmDE933.asmE_of : RoughPlan.ConvId → RoughPlan.UMass → RoughPlan.Tail → RoughPlan.UProdTrunc → RoughPlan.AsmE`

Plan (with `L = log x`, `Z = Zc x κ = exp (L^(1-κ))`, `U = x^(1/5)`, `W = U^(1/2) = x^(1/10)`,
`J = ⌊W⌋₊`, `V = ⌊U⌋₊`, `r = exp (-(L^κ)/20)`):
ConvId writes `Dsum` and `Esum` as sums over `v ∈ Icc 1 V`; split at `J`. For `v ≤ J`, `U/v ≥ W`, so the rate
hypothesis applies; UMass bounds `∑_{v ≤ J} |u v|` and `∑_{v ≤ J} |u v| log v`. Tail bounds the part `J < v ≤ V`,
and `U^(-1/(4 log Z)) = r`. For `E`, UProdTrunc at the real cutoff `W` compares `∑_{v ≤ J} u v` with `cZ Z`, and
`W^(-1/(2 log Z)) = r`. The threshold `x0` makes `Z ≥ e^2`, `log N ≤ 2L ≤ Z` for `N ≤ cA x`, `U ≥ 1`, `L ≥ 1`.
-/

open Finset

namespace AsmDE933

/-! ## Finite sums -/

/-- Split `Icc 1 V` at `J ≤ V`. -/
theorem sum_split (f : ℕ → ℝ) {J V : ℕ} (h : J ≤ V) :
    ∑ v ∈ Icc 1 V, f v = ∑ v ∈ Icc 1 J, f v + ∑ v ∈ Icc (J + 1) V, f v := by
  rw [← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_Icc] at hv1 hv2
    omega

/-- The assembly for `D`: head bounded by `ε` times the `u`-mass, tail given. -/
theorem coreD (u m : ℕ → ℝ) (J V : ℕ) (hJV : J ≤ V) (ε M T : ℝ)
    (hε : ∀ v ∈ Icc 1 J, |m v| ≤ ε) (hε0 : 0 ≤ ε)
    (hmass : ∑ v ∈ Icc 1 J, |u v| ≤ M)
    (htail : |∑ v ∈ Icc (J + 1) V, u v * m v| ≤ T) :
    |∑ v ∈ Icc 1 V, u v * m v| ≤ ε * M + T := by
  have hsplit : ∑ v ∈ Icc 1 V, u v * m v =
      ∑ v ∈ Icc 1 J, u v * m v + ∑ v ∈ Icc (J + 1) V, u v * m v :=
    sum_split (fun v => u v * m v) hJV
  have hhead : |∑ v ∈ Icc 1 J, u v * m v| ≤ ε * M := by
    calc |∑ v ∈ Icc 1 J, u v * m v| ≤ ∑ v ∈ Icc 1 J, |u v * m v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Icc 1 J, ε * |u v| := by
          apply Finset.sum_le_sum
          intro v hv
          rw [abs_mul]
          calc |u v| * |m v| ≤ |u v| * ε := mul_le_mul_of_nonneg_left (hε v hv) (abs_nonneg _)
            _ = ε * |u v| := by ring
      _ = ε * ∑ v ∈ Icc 1 J, |u v| := by rw [Finset.mul_sum]
      _ ≤ ε * M := mul_le_mul_of_nonneg_left hmass hε0
  rw [hsplit]
  calc |∑ v ∈ Icc 1 J, u v * m v + ∑ v ∈ Icc (J + 1) V, u v * m v|
      ≤ |∑ v ∈ Icc 1 J, u v * m v| + |∑ v ∈ Icc (J + 1) V, u v * m v| := abs_add_le _ _
    _ ≤ ε * M + T := add_le_add hhead htail

/-- The assembly for `E`. `G v = l v + lg v * m v` is the inner sum of ConvId; the head is compared with `c`
through `∑_{v ≤ J} u v`. -/
theorem coreE (u G l m lg : ℕ → ℝ) (J V : ℕ) (hJV : J ≤ V) (c ε M1 M2 T P : ℝ)
    (hG : ∀ v, G v = l v + lg v * m v)
    (hε : ∀ v ∈ Icc 1 J, |m v| ≤ ε ∧ |l v + 1| ≤ ε) (hε0 : 0 ≤ ε)
    (hlg : ∀ v ∈ Icc 1 J, 0 ≤ lg v)
    (hmass1 : ∑ v ∈ Icc 1 J, |u v| ≤ M1)
    (hmass2 : ∑ v ∈ Icc 1 J, |u v| * lg v ≤ M2)
    (htail : |∑ v ∈ Icc (J + 1) V, u v * G v| ≤ T)
    (hprod : |∑ v ∈ Icc 1 J, u v - c| ≤ P) :
    |-∑ v ∈ Icc 1 V, u v * G v - c| ≤ P + ε * (M1 + M2) + T := by
  have hsplit : ∑ v ∈ Icc 1 V, u v * G v =
      ∑ v ∈ Icc 1 J, u v * G v + ∑ v ∈ Icc (J + 1) V, u v * G v :=
    sum_split (fun v => u v * G v) hJV
  have hid : ∑ v ∈ Icc 1 J, u v * (G v + 1) = ∑ v ∈ Icc 1 J, u v * G v + ∑ v ∈ Icc 1 J, u v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hH : |∑ v ∈ Icc 1 J, u v * (G v + 1)| ≤ ε * (M1 + M2) := by
    calc |∑ v ∈ Icc 1 J, u v * (G v + 1)| ≤ ∑ v ∈ Icc 1 J, |u v * (G v + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Icc 1 J, (ε * |u v| + ε * (|u v| * lg v)) := by
          apply Finset.sum_le_sum
          intro v hv
          rw [abs_mul, hG v]
          obtain ⟨h1, h2⟩ := hε v hv
          have h3 := hlg v hv
          have h4 : |l v + lg v * m v + 1| ≤ ε + lg v * ε := by
            calc |l v + lg v * m v + 1| = |(l v + 1) + lg v * m v| := by
                  rw [show l v + lg v * m v + 1 = (l v + 1) + lg v * m v by ring]
              _ ≤ |l v + 1| + |lg v * m v| := abs_add_le _ _
              _ = |l v + 1| + lg v * |m v| := by rw [abs_mul, abs_of_nonneg h3]
              _ ≤ ε + lg v * ε := add_le_add h2 (mul_le_mul_of_nonneg_left h1 h3)
          calc |u v| * |l v + lg v * m v + 1| ≤ |u v| * (ε + lg v * ε) :=
                mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
            _ = ε * |u v| + ε * (|u v| * lg v) := by ring
      _ = ε * ∑ v ∈ Icc 1 J, |u v| + ε * ∑ v ∈ Icc 1 J, |u v| * lg v := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ε * M1 + ε * M2 :=
          add_le_add (mul_le_mul_of_nonneg_left hmass1 hε0) (mul_le_mul_of_nonneg_left hmass2 hε0)
      _ = ε * (M1 + M2) := by ring
  rw [hsplit]
  obtain ⟨a1, a2⟩ := abs_le.mp hprod
  obtain ⟨b1, b2⟩ := abs_le.mp hH
  obtain ⟨c1, c2⟩ := abs_le.mp htail
  rw [hid] at b1 b2
  rw [abs_le]
  constructor <;> linarith

/-- The final comparison of constants for `D`. -/
theorem finalD (L lgZ ε r CM CT : ℝ) (hlgZ0 : 0 ≤ lgZ) (hlgZL : lgZ ≤ L) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hCM : 0 ≤ CM) (hCT : 0 ≤ CT) :
    ε * (CM * lgZ) + CT * lgZ * r ≤ (CM + CT) * L * (ε + r) := by
  have hL : 0 ≤ L := le_trans hlgZ0 hlgZL
  have h1 : 0 ≤ CM * ε * (L - lgZ) := mul_nonneg (mul_nonneg hCM hε) (sub_nonneg.mpr hlgZL)
  have h2 : 0 ≤ CT * r * (L - lgZ) := mul_nonneg (mul_nonneg hCT hr) (sub_nonneg.mpr hlgZL)
  have h3 : 0 ≤ CM * L * r := mul_nonneg (mul_nonneg hCM hL) hr
  have h4 : 0 ≤ CT * L * ε := mul_nonneg (mul_nonneg hCT hL) hε
  have e : (CM + CT) * L * (ε + r) = CM * L * ε + CM * L * r + CT * L * ε + CT * L * r := by ring
  have e1 : CM * ε * (L - lgZ) = CM * L * ε - ε * (CM * lgZ) := by ring
  have e2 : CT * r * (L - lgZ) = CT * L * r - CT * lgZ * r := by ring
  rw [e]
  linarith

/-- The final comparison of constants for `E`. -/
theorem finalE (L Z cz lgZ lgN ε r CP CM CT : ℝ)
    (hL1 : 1 ≤ L) (hZ : 0 < Z) (hcz : 0 ≤ cz) (hlgZ0 : 0 ≤ lgZ) (hlgZL : lgZ ≤ L)
    (hlgN : 1 + lgN ≤ 3 * L) (hε : 0 ≤ ε) (hr : 0 ≤ r) (hCP : 0 ≤ CP) (hCM : 0 ≤ CM) (hCT : 0 ≤ CT) :
    (CP * ((1 + lgN) / Z) * cz + CP * lgZ * r) + ε * (CM * lgZ + CM * lgZ ^ 2) + CT * lgZ ^ 2 * r ≤
      (3 * CP + 2 * CM + CT) * (L / Z) * cz + (3 * CP + 2 * CM + CT) * L ^ 2 * (ε + r) := by
  have hL0 : 0 ≤ L := by linarith
  have hLZ : 0 ≤ L / Z := div_nonneg hL0 hZ.le
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hq1 : lgZ ≤ L ^ 2 := le_trans hlgZL hLL
  have hq2 : lgZ ^ 2 ≤ L ^ 2 := by nlinarith
  have e1 : CP * ((1 + lgN) / Z) * cz ≤ 3 * CP * (L / Z) * cz := by
    have h : (1 + lgN) / Z ≤ 3 * L / Z := div_le_div_of_nonneg_right hlgN hZ.le
    calc CP * ((1 + lgN) / Z) * cz ≤ CP * (3 * L / Z) * cz :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hCP) hcz
      _ = 3 * CP * (L / Z) * cz := by ring
  have e2 : CP * lgZ * r ≤ CP * L ^ 2 * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hCP) hr
  have e3 : ε * (CM * lgZ + CM * lgZ ^ 2) ≤ 2 * CM * L ^ 2 * ε := by
    have h : CM * lgZ + CM * lgZ ^ 2 ≤ 2 * CM * L ^ 2 := by nlinarith
    calc ε * (CM * lgZ + CM * lgZ ^ 2) ≤ ε * (2 * CM * L ^ 2) := mul_le_mul_of_nonneg_left h hε
      _ = 2 * CM * L ^ 2 * ε := by ring
  have e4 : CT * lgZ ^ 2 * r ≤ CT * L ^ 2 * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 hCT) hr
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have f1 : 0 ≤ (2 * CM + CT) * (L / Z) * cz := mul_nonneg (mul_nonneg (by linarith) hLZ) hcz
  have f2 : 0 ≤ (3 * CP + CT) * L ^ 2 * ε := mul_nonneg (mul_nonneg (by linarith) hL2) hε
  have f3 : 0 ≤ (2 * CP + 2 * CM) * L ^ 2 * r := mul_nonneg (mul_nonneg (by linarith) hL2) hr
  have e : (3 * CP + 2 * CM + CT) * (L / Z) * cz + (3 * CP + 2 * CM + CT) * L ^ 2 * (ε + r) =
      3 * CP * (L / Z) * cz + (2 * CM + CT) * (L / Z) * cz + 2 * CM * L ^ 2 * ε +
        (3 * CP + CT) * L ^ 2 * ε + (CP + CT) * L ^ 2 * r + (2 * CP + 2 * CM) * L ^ 2 * r := by ring
  have e' : CP * L ^ 2 * r + CT * L ^ 2 * r = (CP + CT) * L ^ 2 * r := by ring
  rw [e]
  linarith

/-! ## The threshold and the exponents -/

/-- `2 L ≤ exp (L ^ a)` once `L ≥ 1` and `L^(a/2) ≥ 2/a + 1` (from `log L ≤ L^(a/2)/(a/2)`). -/
theorem two_mul_le_exp (L a : ℝ) (ha : 0 < a) (hL : 1 ≤ L) (hy : 2 / a + 1 ≤ L ^ (a / 2)) :
    2 * L ≤ Real.exp (L ^ a) := by
  have hL0 : 0 < L := by linarith
  have ha2 : 0 < a / 2 := by linarith
  have hy0 : 0 < L ^ (a / 2) := Real.rpow_pos_of_pos hL0 _
  have hya : L ^ a = (L ^ (a / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring
  have hlog : Real.log L ≤ L ^ (a / 2) / (a / 2) := Real.log_le_rpow_div hL0.le ha2
  have hdiv : L ^ (a / 2) / (a / 2) = 2 / a * L ^ (a / 2) := by
    field_simp
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h2a : 0 < 2 / a := div_pos two_pos ha
  have hsq : 2 / a * L ^ (a / 2) + 1 ≤ (L ^ (a / 2)) ^ 2 := by
    have h1 : L ^ (a / 2) * (2 / a + 1) ≤ L ^ (a / 2) * L ^ (a / 2) := mul_le_mul_of_nonneg_left hy hy0.le
    nlinarith
  have key : Real.log 2 + Real.log L ≤ L ^ a := by
    rw [hya]
    linarith
  calc 2 * L = Real.exp (Real.log 2 + Real.log L) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hL0]
    _ ≤ Real.exp (L ^ a) := Real.exp_le_exp.mpr key

/-- The threshold: eventually in `x`, `x > 0`, `L ≥ 1`, `L^(1-κ) ≥ 2`, `L ≥ log cA` and
`L^((1-κ)/2) ≥ 2/(1-κ) + 1`. -/
theorem threshold (κ cA : ℝ) (hκ1 : κ < 1) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      0 < x ∧ 1 ≤ Real.log x ∧ 2 ≤ Real.log x ^ (1 - κ) ∧ Real.log cA ≤ Real.log x ∧
        2 / (1 - κ) + 1 ≤ Real.log x ^ ((1 - κ) / 2) := by
  have ha : 0 < 1 - κ := by linarith
  have ha2 : 0 < (1 - κ) / 2 := by linarith
  have hL : ∀ᶠ L : ℝ in Filter.atTop,
      1 ≤ L ∧ 2 ≤ L ^ (1 - κ) ∧ Real.log cA ≤ L ∧ 2 / (1 - κ) + 1 ≤ L ^ ((1 - κ) / 2) :=
    (Filter.eventually_ge_atTop 1).and
      (((tendsto_rpow_atTop ha).eventually (Filter.eventually_ge_atTop 2)).and
        ((Filter.eventually_ge_atTop (Real.log cA)).and
          ((tendsto_rpow_atTop ha2).eventually (Filter.eventually_ge_atTop (2 / (1 - κ) + 1)))))
  have hx : ∀ᶠ x : ℝ in Filter.atTop,
      0 < x ∧ (1 ≤ Real.log x ∧ 2 ≤ Real.log x ^ (1 - κ) ∧ Real.log cA ≤ Real.log x ∧
        2 / (1 - κ) + 1 ≤ Real.log x ^ ((1 - κ) / 2)) :=
    (Filter.eventually_gt_atTop 0).and (Real.tendsto_log_atTop.eventually hL)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hx
  exact ⟨x0, fun x h => hx0 x h⟩

/-- `L^κ = L / L^(1-κ)` for `L > 0`. -/
theorem rpow_kappa (L κ : ℝ) (hL : 0 < L) : L ^ κ = L / L ^ (1 - κ) := by
  have h := Real.rpow_sub hL 1 (1 - κ)
  rw [Real.rpow_one] at h
  rw [← h]
  congr 1
  ring

/-- The facts about `x` alone, for `x` past the threshold. -/
theorem geomX (κ x : ℝ) (hκ0 : 0 < κ) (hx : 0 < x) (hL1 : 1 ≤ Real.log x)
    (hLa : 2 ≤ Real.log x ^ (1 - κ)) :
    Real.exp 2 ≤ Rough.Zc x κ ∧
    0 < Rough.Zc x κ ∧
    Real.log (Rough.Zc x κ) = Real.log x ^ (1 - κ) ∧
    0 ≤ Real.log (Rough.Zc x κ) ∧
    Real.log (Rough.Zc x κ) ≤ Real.log x ∧
    1 ≤ x ^ (1 / 5 : ℝ) ∧
    1 ≤ (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) ∧
    (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) = x ^ (1 / 10 : ℝ) ∧
    ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ ≤ ⌊x ^ (1 / 5 : ℝ)⌋₊ ∧
    (x ^ (1 / 5 : ℝ)) ^ (-(1 / (4 * Real.log (Rough.Zc x κ)))) = Real.exp (-(Real.log x ^ κ) / 20) ∧
    ((x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)) ^ (-(1 / (2 * Real.log (Rough.Zc x κ)))) =
      Real.exp (-(Real.log x ^ κ) / 20) := by
  have hL0 : 0 < Real.log x := by linarith
  have hZ : Rough.Zc x κ = Real.exp (Real.log x ^ (1 - κ)) := rfl
  have hlogZ : Real.log (Rough.Zc x κ) = Real.log x ^ (1 - κ) := by rw [hZ, Real.log_exp]
  have hLa0 : 0 < Real.log x ^ (1 - κ) := Real.rpow_pos_of_pos hL0 _
  have hLa0' : Real.log x ^ (1 - κ) ≠ 0 := ne_of_gt hLa0
  have hx1 : 1 ≤ x := by
    by_contra h
    have := Real.log_neg hx (not_le.mp h)
    linarith
  have hU1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hU0 : 0 < x ^ (1 / 5 : ℝ) := by linarith
  have hW1 : 1 ≤ (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) := Real.one_le_rpow hU1 (by norm_num)
  have hWx : (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) = x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_mul hx.le]
    norm_num
  have hWU : (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    calc (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) ≤ (x ^ (1 / 5 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
      _ = x ^ (1 / 5 : ℝ) := Real.rpow_one _
  have hk := rpow_kappa (Real.log x) κ hL0
  refine ⟨?_, Real.exp_pos _, hlogZ, ?_, ?_, hU1, hW1, hWx, Nat.floor_le_floor hWU, ?_, ?_⟩
  · rw [hZ]
    exact Real.exp_le_exp.mpr hLa
  · rw [hlogZ]
    exact hLa0.le
  · rw [hlogZ]
    calc Real.log x ^ (1 - κ) ≤ Real.log x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = Real.log x := Real.rpow_one _
  · rw [hlogZ, Real.rpow_def_of_pos hU0, Real.log_rpow hx]
    congr 1
    rw [hk]
    field_simp
    ring
  · rw [hWx, hlogZ, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx _), Real.log_rpow hx]
    congr 1
    rw [hk]
    field_simp
    ring

/-- The facts about `N`, for `x` past the threshold and `1 ≤ N ≤ cA x`. -/
theorem geomN (κ cA x : ℝ) (N : ℕ) (hκ1 : κ < 1) (hcA : 0 < cA) (hx : 0 < x) (hL1 : 1 ≤ Real.log x)
    (hLcA : Real.log cA ≤ Real.log x) (hy : 2 / (1 - κ) + 1 ≤ Real.log x ^ ((1 - κ) / 2))
    (hN1 : 1 ≤ N) (hNx : (N : ℝ) ≤ cA * x) :
    Real.log N ≤ Rough.Zc x κ ∧ 1 + Real.log N ≤ 3 * Real.log x := by
  have ha : 0 < 1 - κ := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2L : 2 * Real.log x ≤ Rough.Zc x κ := two_mul_le_exp (Real.log x) (1 - κ) ha hL1 hy
  have hlogN : Real.log N ≤ Real.log cA + Real.log x := by
    calc Real.log N ≤ Real.log (cA * x) := Real.log_le_log hN0 hNx
      _ = Real.log cA + Real.log x := Real.log_mul (ne_of_gt hcA) (ne_of_gt hx)
  constructor
  · linarith
  · linarith

/-- `cZ` is nonnegative. -/
theorem cZ_nonneg (Z : ℝ) : 0 ≤ Rough.cZ Z := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  rw [Finset.mem_filter] at hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
  apply div_nonneg <;> linarith

/-- For `v ∈ Icc 1 ⌊U^(1/2)⌋₊` with `U = x^(1/5)`, the cutoff `U/v` is at least `x^(1/10)`. -/
theorem head_cut (x : ℝ) (hx : 0 < x) (v : ℕ) (hv : v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊) :
    x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 5 : ℝ) / (v : ℝ) := by
  rw [Finset.mem_Icc] at hv
  have hU0 : 0 < x ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hx _
  have hW0 : 0 ≤ (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hU0.le _
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv.1
  have hvW : (v : ℝ) ≤ (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
    le_trans (by exact_mod_cast hv.2) (Nat.floor_le hW0)
  have hUW : x ^ (1 / 5 : ℝ) / (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) = (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_sub hU0 1 (1 / 2)
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hWx : (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) = x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_mul hx.le]
    norm_num
  calc x ^ (1 / 10 : ℝ) = x ^ (1 / 5 : ℝ) / (x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by rw [hUW, hWx]
    _ ≤ x ^ (1 / 5 : ℝ) / (v : ℝ) := div_le_div_of_nonneg_left hU0.le (by linarith) hvW

/-! ## AsmD -/

/-- n41: `AsmD` from ConvId (n27), UMass (n29) and Tail (n38). -/
theorem asmD_of (hC : RoughPlan.ConvId) (hM : RoughPlan.UMass) (hT : RoughPlan.Tail) :
    RoughPlan.AsmD := by
  intro hPNT κ cA hκ0 hκ1 hcA
  obtain ⟨CM, hCM⟩ := hM
  obtain ⟨CT, hCT⟩ := hT hPNT
  obtain ⟨x0, hx0⟩ := threshold κ cA hκ1
  refine ⟨max CM 0 + max CT 0, x0, ?_⟩
  intro x hx N hN1 hNx ε hε
  obtain ⟨hxpos, hL1, hLa, hLcA, hy⟩ := hx0 x hx
  obtain ⟨hZ2, hZ0, hlogZ, hlogZ0, hlogZL, hU1, hW1, hWx, hJV, hr4, hr2⟩ :=
    geomX κ x hκ0 hxpos hL1 hLa
  obtain ⟨hlogN, h3L⟩ := geomN κ cA x N hκ1 hcA hxpos hL1 hLcA hy hN1 hNx
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε (x ^ (1 / 10 : ℝ)) le_rfl)
  have hr0 : 0 ≤ Real.exp (-(Real.log x ^ κ) / 20) := (Real.exp_pos _).le
  have hσ : 0 ≤ 1 / (2 * Real.log (Rough.Zc x κ)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two hlogZ0)
  have hmassJ := (hCM (Rough.Zc x κ) hZ2 N hN1 hlogN ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).1
  have hmass : ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, |RoughPlan.u (Rough.Zc x κ) N v| ≤
      max CM 0 * Real.log (Rough.Zc x κ) := by
    calc ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, |RoughPlan.u (Rough.Zc x κ) N v|
        ≤ ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
            |RoughPlan.u (Rough.Zc x κ) N v| * (v : ℝ) ^ (1 / (2 * Real.log (Rough.Zc x κ))) := by
          apply Finset.sum_le_sum
          intro v hv
          have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hv1 hσ)
      _ ≤ CM * Real.log (Rough.Zc x κ) := hmassJ
      _ ≤ max CM 0 * Real.log (Rough.Zc x κ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlogZ0
  have htail0 := (hCT (Rough.Zc x κ) (x ^ (1 / 5 : ℝ)) hZ2 hU1 N hN1 hlogN).1
  rw [hr4] at htail0
  have htail : |∑ v ∈ Icc (⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 5 : ℝ)⌋₊,
      RoughPlan.u (Rough.Zc x κ) N v *
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
      max CT 0 * Real.log (Rough.Zc x κ) * Real.exp (-(Real.log x ^ κ) / 20) :=
    le_trans htail0
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogZ0) hr0)
  have hhead : ∀ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
      |∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε :=
    fun v hv => hε _ (head_cut x hxpos v hv)
  rw [hC.2.2.1 x κ N]
  have key := coreD (fun v => RoughPlan.u (Rough.Zc x κ) N v)
    (fun v => ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
    _ _ hJV ε _ _ hhead hε0 hmass htail
  refine le_trans key ?_
  exact finalD (Real.log x) (Real.log (Rough.Zc x κ)) ε _ (max CM 0) (max CT 0) hlogZ0 hlogZL hε0 hr0
    (le_max_right _ _) (le_max_right _ _)

/-! ## AsmE -/

/-- n42: `AsmE` from ConvId (n27), UMass (n29), Tail (n38) and UProdTrunc (n40). -/
theorem asmE_of (hC : RoughPlan.ConvId) (hM : RoughPlan.UMass) (hT : RoughPlan.Tail)
    (hP : RoughPlan.UProdTrunc) : RoughPlan.AsmE := by
  intro hPNT κ cA hκ0 hκ1 hcA
  obtain ⟨CM, hCM⟩ := hM
  obtain ⟨CT, hCT⟩ := hT hPNT
  obtain ⟨CP, hCP⟩ := hP
  obtain ⟨x0, hx0⟩ := threshold κ cA hκ1
  refine ⟨3 * max CP 0 + 2 * max CM 0 + max CT 0, x0, ?_⟩
  intro x hx N hN1 hNx ε hε
  obtain ⟨hxpos, hL1, hLa, hLcA, hy⟩ := hx0 x hx
  obtain ⟨hZ2, hZ0, hlogZ, hlogZ0, hlogZL, hU1, hW1, hWx, hJV, hr4, hr2⟩ :=
    geomX κ x hκ0 hxpos hL1 hLa
  obtain ⟨hlogN, h3L⟩ := geomN κ cA x N hκ1 hcA hxpos hL1 hLcA hy hN1 hNx
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε (x ^ (1 / 10 : ℝ)) le_rfl).1
  have hr0 : 0 ≤ Real.exp (-(Real.log x ^ κ) / 20) := (Real.exp_pos _).le
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hσ : 0 ≤ 1 / (2 * Real.log (Rough.Zc x κ)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two hlogZ0)
  obtain ⟨hmassJ1, hmassJ2⟩ :=
    hCM (Rough.Zc x κ) hZ2 N hN1 hlogN ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊
  have hmass1 : ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, |RoughPlan.u (Rough.Zc x κ) N v| ≤
      max CM 0 * Real.log (Rough.Zc x κ) := by
    calc ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, |RoughPlan.u (Rough.Zc x κ) N v|
        ≤ ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
            |RoughPlan.u (Rough.Zc x κ) N v| * (v : ℝ) ^ (1 / (2 * Real.log (Rough.Zc x κ))) := by
          apply Finset.sum_le_sum
          intro v hv
          have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hv1 hσ)
      _ ≤ CM * Real.log (Rough.Zc x κ) := hmassJ1
      _ ≤ max CM 0 * Real.log (Rough.Zc x κ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlogZ0
  have hmass2 : ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
      |RoughPlan.u (Rough.Zc x κ) N v| * Real.log (v : ℝ) ≤
      max CM 0 * Real.log (Rough.Zc x κ) ^ 2 := by
    calc ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
          |RoughPlan.u (Rough.Zc x κ) N v| * Real.log (v : ℝ)
        ≤ ∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
            |RoughPlan.u (Rough.Zc x κ) N v| * (v : ℝ) ^ (1 / (2 * Real.log (Rough.Zc x κ))) *
              Real.log (v : ℝ) := by
          apply Finset.sum_le_sum
          intro v hv
          have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
          have hs : 1 ≤ (v : ℝ) ^ (1 / (2 * Real.log (Rough.Zc x κ))) := Real.one_le_rpow hv1 hσ
          have hl : 0 ≤ Real.log (v : ℝ) := Real.log_natCast_nonneg v
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hs) hl
      _ ≤ CM * Real.log (Rough.Zc x κ) ^ 2 := hmassJ2
      _ ≤ max CM 0 * Real.log (Rough.Zc x κ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have htail0 := (hCT (Rough.Zc x κ) (x ^ (1 / 5 : ℝ)) hZ2 hU1 N hN1 hlogN).2
  rw [hr4] at htail0
  have htail : |∑ v ∈ Icc (⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 5 : ℝ)⌋₊,
      RoughPlan.u (Rough.Zc x κ) N v *
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ)| ≤
      max CT 0 * Real.log (Rough.Zc x κ) ^ 2 * Real.exp (-(Real.log x ^ κ) / 20) :=
    le_trans htail0
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hr0)
  have hprod0 := hCP (Rough.Zc x κ) hZ2 N hN1 hlogN ((x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)) hW1
  rw [hr2] at hprod0
  have hprod : |∑ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, RoughPlan.u (Rough.Zc x κ) N v -
        Rough.cZ (Rough.Zc x κ)| ≤
      max CP 0 * ((1 + Real.log (N : ℝ)) / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
        max CP 0 * Real.log (Rough.Zc x κ) * Real.exp (-(Real.log x ^ κ) / 20) := by
    refine le_trans hprod0 (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg (by linarith) hZ0.le)) (cZ_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogZ0) hr0
  have hhead : ∀ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊,
      |∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
      |∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε :=
    fun v hv => hε _ (head_cut x hxpos v hv)
  have hG : ∀ v : ℕ,
      ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ) =
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) +
          Real.log (v : ℝ) *
            ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := by
    intro v
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hlg : ∀ v ∈ Icc 1 ⌊(x ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ)⌋₊, 0 ≤ Real.log (v : ℝ) :=
    fun v _ => Real.log_natCast_nonneg v
  rw [hC.2.2.2 x κ N]
  have key := coreE (fun v => RoughPlan.u (Rough.Zc x κ) N v)
    (fun v => ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ))
    (fun v => ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ))
    (fun v => ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
    (fun v => Real.log (v : ℝ))
    _ _ hJV (Rough.cZ (Rough.Zc x κ)) ε _ _ _ _ hG hhead hε0 hlg hmass1 hmass2 htail hprod
  refine le_trans key ?_
  exact finalE (Real.log x) (Rough.Zc x κ) (Rough.cZ (Rough.Zc x κ)) (Real.log (Rough.Zc x κ))
    (Real.log (N : ℝ)) ε _ (max CP 0) (max CM 0) (max CT 0) hL1 hZ0 (cZ_nonneg _) hlogZ0 hlogZL h3L hε0 hr0
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

end AsmDE933

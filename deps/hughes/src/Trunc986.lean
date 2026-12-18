import Trunc986B

/-! `CofTypeI959.Truncation` (node n140).
Assumes the frozen statements of n138 (`CofTypeITrunc959.FiniteError`) and n125
(`CofTypeITrunc959.HolderFourth`), in that order. FiniteError bounds `‖diff‖^4` by
`#T^2 · ∑ τ_3^4 · ∑ τ(𝔞n+ν)^4`; `card_T` (Rankin with PrimeBounds clause 3) bounds `#T`, and
`tau3_moment`, `div_moment` (HigherMoments clause 3 with SummatoryTau) bound the two sums; the
factor `exp(-L^κ/50)` absorbs every power of `L` for large `x`. -/

open Finset ArcsAL Filter

namespace Trunc986

/-- `card_T` for any decidability instance of the filter (FiniteError's filter was elaborated
under `open Classical`). -/
theorem card_T_any (C3 : ℝ)
    (hC3 : ∀ Z : ℝ, Real.exp 4 ≤ Z →
      ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + 1 / Real.log Z))⁻¹ ≤
        C3 * Real.log Z)
    (κ x : ℝ) (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (hu : 4 ≤ Real.log x ^ (1 - κ))
    (inst : DecidablePred (fun n : ℕ => x ^ (1 / 100 : ℝ) < (sPart (Rough.Zc x κ) n : ℝ))) :
    ((@Finset.filter ℕ (fun n : ℕ => x ^ (1 / 100 : ℝ) < (sPart (Rough.Zc x κ) n : ℝ)) inst
        (Ioc ⌊x⌋₊ ⌊2 * x⌋₊)).card : ℝ) ≤
      2 * x * Real.exp (-(Real.log x ^ κ) / 100) * (C3 * Real.log x ^ (1 - κ)) := by
  convert card_T C3 hC3 κ x hx hL hu

/-- The last step: from `D^4 ≤ c^2 s1 s2` and bounds for `c, s1, s2` to `D ≤ R`. -/
theorem final_step (D cT s1 s2 T0 B1 B2 R : ℝ) (hF : D ^ 4 ≤ cT ^ 2 * s1 * s2)
    (hc0 : 0 ≤ cT) (hc : cT ≤ T0) (hs10 : 0 ≤ s1) (hs1 : s1 ≤ B1) (hs20 : 0 ≤ s2)
    (hs2 : s2 ≤ B2) (hfin : T0 ^ 2 * B1 * B2 ≤ R ^ 4) (hD : 0 ≤ D) (hR : 0 ≤ R) : D ≤ R := by
  have hT0 : 0 ≤ T0 := hc0.trans hc
  have hB1 : 0 ≤ B1 := hs10.trans hs1
  have h1 : cT ^ 2 ≤ T0 ^ 2 := pow_le_pow_left₀ hc0 hc 2
  have h2 : cT ^ 2 * s1 ≤ T0 ^ 2 * B1 := mul_le_mul h1 hs1 hs10 (by positivity)
  have h3 : cT ^ 2 * s1 * s2 ≤ T0 ^ 2 * B1 * B2 := mul_le_mul h2 hs2 hs20 (by positivity)
  have h4 : D ^ 4 ≤ R ^ 4 := (hF.trans h3).trans hfin
  exact (pow_le_pow_iff_left₀ hD hR (by norm_num)).mp h4

theorem truncation (hFE : CofTypeITrunc959.FiniteError) (hH4 : CofTypeITrunc959.HolderFourth) :
    CofTypeI959.Truncation := by
  intro hPB hFb hST hHM hCo κ A fa ν hκ0 hκ1 hA hfa
  obtain ⟨C3, hC3⟩ := hPB.2.2
  set K : ℝ := 24 * fa * C3 ^ 2 * 3 ^ 95 + 1 with hKdef
  have hK0 : 0 < K := by positivity
  have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
  -- the conditions on `x`, each true for all large `x`
  have ev1 : ∀ᶠ x : ℝ in atTop, |(ν : ℝ)| + 1 ≤ x := eventually_ge_atTop _
  have ev2 : ∀ᶠ x : ℝ in atTop, 1 + Real.log (3 * fa) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have ev3 : ∀ᶠ x : ℝ in atTop, 4 ≤ Real.log x ^ (1 - κ) :=
    ((tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop).eventually_ge_atTop 4
  have ev4 : ∀ᶠ x : ℝ in atTop,
      K * Real.log x ^ (97 : ℕ) * Real.exp (-(Real.log x ^ κ) / 50) ≤
        (Real.log x ^ (-A)) ^ 4 := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((97 + 4 * A) / κ) (1 / 50)
      (by norm_num)
    have h2 : Tendsto (fun x => Real.log x ^ κ) atTop atTop :=
      (tendsto_rpow_atTop hκ0).comp Real.tendsto_log_atTop
    have h3 := (h1.comp h2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / K by positivity))
    filter_upwards [h3, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
    simp only [Function.comp] at hx
    have hL0 : 0 < Real.log x := by linarith
    set L := Real.log x with hLdef
    have e1 : (L ^ κ) ^ ((97 + 4 * A) / κ) = L ^ (97 + 4 * A) := by
      rw [← Real.rpow_mul hL0.le]
      congr 1
      field_simp
    have e2 : Real.exp (-(1 / 50) * L ^ κ) = Real.exp (-(L ^ κ) / 50) := by
      congr 1
      ring
    rw [e1, e2] at hx
    have e3 : (L ^ (-A)) ^ 4 = (L ^ (4 * A))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]
      congr 1
      push_cast
      ring
    have e4 : L ^ (97 + 4 * A) = L ^ (97 : ℕ) * L ^ (4 * A) := by
      rw [Real.rpow_add hL0, ← Real.rpow_natCast]
      norm_num
    rw [e4] at hx
    have hx' := (lt_div_iff₀ hK0).mp hx
    rw [e3, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    have : K * L ^ (97 : ℕ) * Real.exp (-(L ^ κ) / 50) * L ^ (4 * A) =
        L ^ (97 : ℕ) * L ^ (4 * A) * Real.exp (-(L ^ κ) / 50) * K := by ring
    rw [this]
    exact hx'.le
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨1, x0, fun x hx X ξ γ g hdisj hξ hγ hg => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hx0 x hx
  have hlog3 : 0 ≤ Real.log (3 * fa) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ Real.log x := by linarith
  have hx1 : 1 ≤ x := by linarith [abs_nonneg (ν : ℝ)]
  have hxpos : 0 < x := by linarith
  -- FiniteError (n138)
  have hpos : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 1 ≤ ((fa : ℤ) * n + ν).toNat := by
    intro n hn
    have := affine_pos fa ν x hfa h1 n hn
    omega
  have hF := hFE hCo hFb hH4 X ξ γ g fa ν x κ hx1 hdisj hξ hγ hg hpos
  -- C3 ≥ 0, since 0 ≤ #T ≤ 2 x e (C3 u)
  have hTmine := card_T C3 hC3 κ x hx1 hL1 h3
  have hL0 : 0 < Real.log x := by linarith
  have hu0 : 0 < Real.log x ^ (1 - κ) := Real.rpow_pos_of_pos hL0 _
  have hC30 : 0 ≤ C3 := by
    have h2xe : 0 < 2 * x * Real.exp (-(Real.log x ^ κ) / 100) := by positivity
    have hC3u : 0 ≤ C3 * Real.log x ^ (1 - κ) :=
      (mul_nonneg_iff_of_pos_left h2xe).mp ((Nat.cast_nonneg _).trans hTmine)
    by_contra hneg
    have : C3 * Real.log x ^ (1 - κ) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hu0
    linarith
  have hR0 : 0 ≤ 1 * x * Real.log x ^ (-A) := by
    have := Real.rpow_pos_of_pos hL0 (-A)
    positivity
  refine final_step _ _ _ _ _ _ _ _ hF (Nat.cast_nonneg _)
    (card_T_any C3 hC3 κ x hx1 hL1 h3 _)
    (Finset.sum_nonneg (fun n _ => by positivity)) (tau3_moment hST hHM x hx1)
    (Finset.sum_nonneg (fun n _ => by positivity)) (div_moment hST hHM fa ν x hfa h1)
    ?_ (norm_nonneg _) hR0
  -- the scalar inequality
  have hl2 : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hxpos.ne'
  have hl3 : Real.log (3 * fa * x) = Real.log (3 * fa) + Real.log x :=
    Real.log_mul (by positivity) hxpos.ne'
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set L := Real.log x with hLdef
  set u := L ^ (1 - κ) with hudef
  set e := Real.exp (-(L ^ κ) / 100) with hedef
  have huL : u ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show 1 - κ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have he0 : 0 < e := Real.exp_pos _
  have he2 : e ^ 2 = Real.exp (-(L ^ κ) / 50) := by
    rw [sq, hedef, ← Real.exp_add]
    congr 1
    ring
  have hA1 : (2 * x * e * (C3 * u)) ^ 2 ≤ (2 * x * e * (C3 * L)) ^ 2 := by
    have hb : 0 ≤ 2 * x * e * (C3 * u) := by positivity
    have hle : 2 * x * e * (C3 * u) ≤ 2 * x * e * (C3 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huL hC30) (by positivity)
    exact pow_le_pow_left₀ hb hle 2
  have hA2 : (1 + Real.log (2 * x)) ^ 80 ≤ (3 * L) ^ 80 := by
    have h0 : 0 ≤ 1 + Real.log (2 * x) := by rw [hl2]; linarith
    exact pow_le_pow_left₀ h0 (by rw [hl2]; linarith) 80
  have hA3 : (1 + Real.log (3 * fa * x)) ^ 15 ≤ (3 * L) ^ 15 := by
    have h0 : 0 ≤ 1 + Real.log (3 * fa * x) := by rw [hl3]; linarith
    exact pow_le_pow_left₀ h0 (by rw [hl3]; linarith) 15
  have hB2 : 0 ≤ 2 * x * (1 + Real.log (2 * x)) ^ 80 := by
    have h0 : 0 ≤ 1 + Real.log (2 * x) := by rw [hl2]; linarith
    positivity
  have hB3 : 0 ≤ 3 * fa * x * (1 + Real.log (3 * fa * x)) ^ 15 := by
    have h0 : 0 ≤ 1 + Real.log (3 * fa * x) := by rw [hl3]; linarith
    positivity
  calc (2 * x * e * (C3 * u)) ^ 2 * (2 * x * (1 + Real.log (2 * x)) ^ 80) *
        (3 * fa * x * (1 + Real.log (3 * fa * x)) ^ 15)
        ≤ (2 * x * e * (C3 * L)) ^ 2 * (2 * x * (3 * L) ^ 80) * (3 * fa * x * (3 * L) ^ 15) := by
          have i1 : 2 * x * (1 + Real.log (2 * x)) ^ 80 ≤ 2 * x * (3 * L) ^ 80 :=
            mul_le_mul_of_nonneg_left hA2 (by positivity)
          have i2 : 3 * fa * x * (1 + Real.log (3 * fa * x)) ^ 15 ≤ 3 * fa * x * (3 * L) ^ 15 :=
            mul_le_mul_of_nonneg_left hA3 (by positivity)
          have i3 := mul_le_mul hA1 i1 hB2 (by positivity)
          exact mul_le_mul i3 i2 hB3 (by positivity)
    _ = (24 * fa * C3 ^ 2 * 3 ^ 95) * x ^ 4 * (L ^ (97 : ℕ) * e ^ 2) := by ring
    _ ≤ K * x ^ 4 * (L ^ (97 : ℕ) * e ^ 2) := by
          have hKle : 24 * fa * C3 ^ 2 * 3 ^ 95 ≤ K := by
            rw [hKdef]
            exact le_add_of_nonneg_right zero_le_one
          have hpos' : 0 ≤ x ^ 4 * (L ^ (97 : ℕ) * e ^ 2) := by positivity
          have hm := mul_le_mul_of_nonneg_right hKle hpos'
          calc (24 * fa * C3 ^ 2 * 3 ^ 95) * x ^ 4 * (L ^ (97 : ℕ) * e ^ 2)
              = (24 * fa * C3 ^ 2 * 3 ^ 95) * (x ^ 4 * (L ^ (97 : ℕ) * e ^ 2)) := by ring
            _ ≤ K * (x ^ 4 * (L ^ (97 : ℕ) * e ^ 2)) := hm
            _ = K * x ^ 4 * (L ^ (97 : ℕ) * e ^ 2) := by ring
    _ = x ^ 4 * (K * L ^ (97 : ℕ) * Real.exp (-(L ^ κ) / 50)) := by rw [he2]; ring
    _ ≤ x ^ 4 * (L ^ (-A)) ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (1 * x * L ^ (-A)) ^ 4 := by ring

end Trunc986

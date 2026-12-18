import HeadTargets
import HeadPlan602

/-!
# unit: H (n26, the paper line 1037) from the frozen statements of the decomposition (n46)

`H617.h_of : Split → Avg → Scales → GcdBound → T0Bound → WIns → H`.
`Split` is in the frozen `HeadTargets` (n24); `Avg`, `Scales`, `GcdBound`, `T0Bound`, `WIns` are in the
frozen `HeadPlan602` (namespace `EngineHeadPlan`). Nothing frozen is restated; fresh namespace `H617`.

Route: Split; Avg (ξ to a unimodular σ); `copSum σ = T0-sum + W-sum + pairSum σ` (finite algebra,
`cop_decomp`); Scales (n ≤ L, 2^n Y M ≤ x^2, omissions below 2^n, band primes ≤ Z, so the Z-sifted β avoids
every site); OBodyIn at σ, n; the scalar comparison `combine` with L ≥ 1, f ≥ 1, Y ≥ 1, f ≤ cY Y, n ≤ L.
-/

namespace H617

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead EngineHeadPlan

/-- The scalar part of the composition. The four bounds give the bound of `HBody` with
`Ch = |CG| + |CT| cY + |CW| + |CO|`. -/
theorem combine
    (Y M N S2 L f x E0 A0 cY CG CT CW CO n qN cN gN tN wN oN : ℝ)
    (hY : 1 ≤ Y) (hM : 0 < M) (hN : 0 < N) (hS2 : 0 ≤ S2) (hL : 1 ≤ L) (hf : 1 ≤ f)
    (hfY : f ≤ cY * Y) (hcY : 0 < cY) (hx : 0 < x) (hn0 : 0 ≤ n) (hnL : n ≤ L)
    (hq : qN ≤ cN + gN) (hc : cN ≤ tN + wN + oN)
    (hg : gN ≤ CG * (Y * M * N) * S2 * L ^ (3 * A0 + 3) * f⁻¹)
    (ht : tN ≤ CT * (M * N) * S2 * L ^ (3 * A0 + 3))
    (hw : wN ≤ CW * (Y * M * N) * S2 * L ^ (3 * A0 + 4) * f⁻¹)
    (ho : oN ≤ CO * n * (Y * M * N) * S2 *
      (L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) :
    qN ≤ (|CG| + |CT| * cY + |CW| + |CO|) * (Y * M * N) * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hf0 : 0 < f := lt_of_lt_of_le one_pos hf
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY
  have hP : 0 ≤ Y * M * N := mul_nonneg (mul_nonneg hY0 hM.le) hN.le
  have hPS : 0 ≤ Y * M * N * S2 := mul_nonneg hP hS2
  have hE : 0 ≤ L ^ (-E0) := Real.rpow_nonneg hL0.le _
  have hX : 0 ≤ x ^ (-(1 / 4000 : ℝ)) := Real.rpow_nonneg hx.le _
  have hL3 : 0 ≤ L ^ (3 * A0 + 3) := Real.rpow_nonneg hL0.le _
  have hF3 : 0 ≤ f ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hf0.le _
  have hT0 : 0 ≤ L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) := mul_nonneg hL3 hF3
  have hTB : L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) ≤
      L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) := by
    linarith
  have hB0 : 0 ≤ L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) :=
    le_trans hT0 hTB
  have hfinv : f⁻¹ ≤ f ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  have hfinv0 : 0 ≤ f⁻¹ := inv_nonneg.mpr hf0.le
  -- (a), (c): `L^(3A0+3) f⁻¹ ≤ B`
  have hkey : L ^ (3 * A0 + 3) * f⁻¹ ≤
      L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) :=
    le_trans (mul_le_mul_of_nonneg_left hfinv hL3) hTB
  have hkey0 : 0 ≤ L ^ (3 * A0 + 3) * f⁻¹ := mul_nonneg hL3 hfinv0
  -- the gcd terms
  have hgN : gN ≤ |CG| * (Y * M * N * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
    calc gN ≤ CG * (Y * M * N) * S2 * L ^ (3 * A0 + 3) * f⁻¹ := hg
      _ = CG * (Y * M * N * S2 * (L ^ (3 * A0 + 3) * f⁻¹)) := by ring
      _ ≤ |CG| * (Y * M * N * S2 * (L ^ (3 * A0 + 3) * f⁻¹)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hPS hkey0)
      _ ≤ |CG| * (Y * M * N * S2 * (L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact le_trans hkey (le_mul_of_one_le_left hB0 hL)
      _ = |CG| * (Y * M * N * S2 * L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
  -- the terms with `1 - w`
  have hpow4 : L ^ (3 * A0 + 4) = L ^ (3 * A0 + 3) * L := by
    rw [show 3 * A0 + 4 = (3 * A0 + 3) + 1 by ring]
    exact Real.rpow_add_one hL0.ne' _
  have hwN : wN ≤ |CW| * (Y * M * N * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
    calc wN ≤ CW * (Y * M * N) * S2 * L ^ (3 * A0 + 4) * f⁻¹ := hw
      _ = CW * (Y * M * N * S2 * L * (L ^ (3 * A0 + 3) * f⁻¹)) := by rw [hpow4]; ring
      _ ≤ |CW| * (Y * M * N * S2 * L * (L ^ (3 * A0 + 3) * f⁻¹)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (mul_nonneg hPS hL0.le) hkey0)
      _ ≤ |CW| * (Y * M * N * S2 * L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hkey (mul_nonneg hPS hL0.le)
  -- the `t = 0` (T0) terms: `1 ≤ cY Y f^(-1/3)` from `f ≤ cY Y`, `f ≥ 1`
  have hcYf : 1 ≤ cY * Y * f ^ (-(1 / 3 : ℝ)) := by
    have h1 : 1 ≤ cY * Y * f⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div hf0).mpr hfY
    have h2 : 0 ≤ cY * Y := le_trans hf0.le hfY
    exact le_trans h1 (mul_le_mul_of_nonneg_left hfinv h2)
  have hMN : 0 ≤ M * N * S2 * L ^ (3 * A0 + 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg hM.le hN.le) hS2) hL3
  have htN : tN ≤ |CT| * cY * (Y * M * N * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
    calc tN ≤ CT * (M * N) * S2 * L ^ (3 * A0 + 3) := ht
      _ = CT * (M * N * S2 * L ^ (3 * A0 + 3)) := by ring
      _ ≤ |CT| * (M * N * S2 * L ^ (3 * A0 + 3)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hMN
      _ ≤ |CT| * (M * N * S2 * L ^ (3 * A0 + 3) * (cY * Y * f ^ (-(1 / 3 : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact le_mul_of_one_le_right hMN hcYf
      _ = |CT| * cY * (Y * M * N * S2 * (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)))) := by ring
      _ ≤ |CT| * cY * (Y * M * N * S2 * (L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) hcY.le)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact le_trans hTB (le_mul_of_one_le_left hB0 hL)
      _ = |CT| * cY * (Y * M * N * S2 * L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
  -- the operator terms: `n ≤ L` and `L^(3A0) ≤ L^(3A0+3)`
  have hL3' : L ^ (3 * A0) ≤ L ^ (3 * A0 + 3) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hL30 : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hL0.le _
  have hB' : L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) ≤
      L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) := by
    have := mul_le_mul_of_nonneg_right hL3' hF3
    linarith
  have hB'0 : 0 ≤ L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))) := by
    have := mul_nonneg hL30 hF3
    linarith
  have hoN : oN ≤ |CO| * (Y * M * N * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by
    calc oN ≤ CO * n * (Y * M * N) * S2 *
          (L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := ho
      _ = CO * (Y * M * N * S2 *
          (n * (L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) := by ring
      _ ≤ |CO| * (Y * M * N * S2 *
          (n * (L ^ (-E0) + (L ^ (3 * A0) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hPS (mul_nonneg hn0 hB'0))
      _ ≤ |CO| * (Y * M * N * S2 * (L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact mul_le_mul hnL hB' hB'0 hL0.le
      _ = |CO| * (Y * M * N * S2 * L *
            (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
  have hfin : (|CG| + |CT| * cY + |CW| + |CO|) * (Y * M * N) * S2 * L *
      (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) =
      |CG| * (Y * M * N * S2 * L *
        (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) +
      |CT| * cY * (Y * M * N * S2 * L *
        (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) +
      |CW| * (Y * M * N * S2 * L *
        (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) +
      |CO| * (Y * M * N * S2 * L *
        (L ^ (-E0) + (L ^ (3 * A0 + 3) * f ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
  rw [hfin]
  linarith

/-- `copSum σ = (T0-sum) + (W-sum) + pairSum σ`: finite algebra over the coprime pairs, with
`Dfull = (Dfull - Dprim) + (1 - w) Dprim + w Dprim`. -/
theorem cop_decomp (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) :
    copSum X k L A0 ν M N σ α β =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ a : Tup X, ∑ b : Tup X,
            (if Nat.Coprime (aval a) (aval b) then
              sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
                (Dfull k L A0 ν α β M N (aval a) (aval b) - Dprim k L A0 ν α β M N (aval a) (aval b))
            else 0) +
        ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ a : Tup X, ∑ b : Tup X,
            (if Nat.Coprime (aval a) (aval b) then
              sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * ((1 - wAB X a b : ℝ) : ℂ) *
                Dprim k L A0 ν α β M N (aval a) (aval b)
            else 0) +
        pairSum X k L A0 ν M N σ α β := by
  unfold copSum pairSum
  rw [← mul_add, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs
  · push_cast
    ring
  · simp

/-- H (n26) from Split (n24), Avg, Scales, GcdBound, T0Bound and WIns. -/
theorem h_of (hS : EngineHead.Split) (hA : EngineHeadPlan.Avg) (hSc : EngineHeadPlan.Scales)
    (hG : EngineHeadPlan.GcdBound) (hT : EngineHeadPlan.T0Bound) (hW : EngineHeadPlan.WIns) :
    EngineHead.H := by
  rintro ⟨hO, hWin⟩
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ hv0
  obtain ⟨CO, xO, hOb⟩ := hO ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψ hψc hψm hψT hψ1 hν hc hκ
    hθ hθκ hE0 hA0 hKE hCf hcY hcθ
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := Nat.one_le_cast.mpr hK0
  have hCf0 : 0 < Cflat := by linarith
  obtain ⟨xS, hScb⟩ := hSc K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hc hκ hθ hθκ hCf0 hcY hcθ
  obtain ⟨CG, xG, hGb⟩ := hG ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  obtain ⟨CT, xT, hTb⟩ := hT ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  obtain ⟨CW, xW, hWb⟩ := hW hWin ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1
    hν hc hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  refine ⟨|CG| + |CT| * cY + |CW| + |CO|,
    max (max (max xO xS) (max xG xT)) (max xW (max (Real.exp 1) ((|(ν : ℝ)| + 1) ^ (6 : ℕ)))), ?_⟩
  intro x hx X hX k M N Sa Sb ξ α β hR hJ hV hM hN hMN hξ hα hSa hβ hSb
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxO, hxS⟩, hxG, hxT⟩, hxW, hxe, hxν⟩ := hx
  -- scalar facts: x > 0, L = log x ≥ 1, M, N > 0, |ν| < M N
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hx6 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hM0 : 0 < M := lt_of_lt_of_le hx6 hM
  have hN0 : 0 < N := lt_of_lt_of_le hx6 hN
  have hν6 : |(ν : ℝ)| + 1 ≤ x ^ (1 / 6 : ℝ) := by
    have h0 : (0 : ℝ) ≤ |(ν : ℝ)| + 1 := by positivity
    have h1 : ((|(ν : ℝ)| + 1) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg h0 6) hxν (by norm_num)
    have h2 : ((|(ν : ℝ)| + 1) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = |(ν : ℝ)| + 1 := by
      rw [show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast h0 (by norm_num)
    rw [h2] at h1
    exact h1
  have hνMN : |(ν : ℝ)| < M * N := by
    have h1 : 1 ≤ M := by linarith [abs_nonneg (ν : ℝ)]
    have h2 : |(ν : ℝ)| + 1 ≤ N := le_trans hν6 hN
    have h3 : N ≤ M * N := le_mul_of_one_le_left hN0.le h1
    linarith
  -- Split
  have hsplit := hS X k (Real.log x) A0 ν M N ξ α β hM0 hN0 hνMN (fun m hm => (hα m hm).1)
    (fun s hs => (hβ s hs).1)
  -- Avg
  obtain ⟨σ, hσ, hAvg⟩ := hA X k (Real.log x) A0 ν M N ξ α β hξ
  -- Scales
  obtain ⟨⟨n, hnL, h2n, hom⟩, hZ⟩ := hScb x hxS X hX k M N hR hJ hN hMN
  -- BHyp: Y ≥ 1, f ≤ cY Y, w_1 ≥ Cflat log L ≥ 0 so f ≥ 1
  obtain ⟨_, _, hw, _, hY1, hfY⟩ := hR.1
  have hf1 : 1 ≤ BFirst K0 hK0 X hX := by
    unfold BFirst
    apply Real.one_le_exp
    exact le_trans (mul_nonneg hCf0.le (Real.log_nonneg hL1)) (hw _)
  -- the Z-sifted β avoids every site
  have hβ' : ∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
      ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hβ s hs
    refine ⟨h1, h2, ?_⟩
    rintro ⟨i, p, hp⟩
    exact h3 p (Finset.mem_filter.1 hp).2 (hZ i p hp)
  have hYM : x ^ (1 / 6 : ℝ) ≤ k.Y * M := le_trans hM (le_mul_of_one_le_left hM0.le hY1)
  -- the four bounds
  have hOn := hOb x hxO X hX k M N Sa Sb σ α β n hR hJ hM0 hYM hN h2n hσ hα hSa hβ' hSb hom
  have hGn := hGb x hxG X hX k M N Sa Sb ξ α β hR hJ hV hM hN hMN hξ hα hSa hβ hSb
  have hTn := hTb x hxT X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hα hSa hβ hSb
  have hWn := hWb x hxW X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hα hSa hβ hSb
  -- the norm chain
  have hq : ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
      ‖copSum X k (Real.log x) A0 ν M N ξ α β‖ + ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  refine combine k.Y M N ((Sa * Sb) ^ 2) (Real.log x) (BFirst K0 hK0 X hX) x E0 A0 cY CG CT CW CO
    (n : ℝ) _ _ _ _ _ _ hY1 hM0 hN0 (sq_nonneg _) hL1 hf1 hfY hcY hx0 (Nat.cast_nonneg n) hnL hq ?_
    hGn hTn hWn hOn
  refine le_trans hAvg ?_
  rw [cop_decomp]
  exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)

end H617

import T3RectB

/-! Local proof of `Cof2T3.T3Rect` (n87): `EngineBody` at `(C, D, cX) = (2, D, 𝔞)`
with `M = 𝔞D1`, `N = x/D1`, `γ' = γ ∘ toNat`, `α = alpha` (Adm with `v = 0`, `g0 = 1_{𝔞}`), `β = beta`,
`x0 = max (max xe 2^30) (max |ν| (exp (max 1 (log 𝔞))^(1/(1-κ))))`, and `RectSum = EngSum` (`rect_eq`). -/

namespace Cof2T3RectProof

open Finset

theorem t3rect : Cof2T3.T3Rect := by
  intro hE c κ θ D fa hc hκ hθ hθκ hD hfa
  have hκ1 : κ < 1 := by linarith
  have hfaR : (0 : ℝ) < (fa : ℝ) := by exact_mod_cast (show 0 < fa by omega)
  obtain ⟨K0, hK0, Cflat0, hE2⟩ := hE c κ θ 2 D (fa : ℝ) hc hκ hθ hθκ (by norm_num) hD hfaR
  refine ⟨K0, hK0, Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨Ch, xe, hE3⟩ := hE2 Cflat hCflat ν hν
  refine ⟨Ch, max (max xe ((2 : ℝ) ^ (30 : ℕ)))
    (max |(ν : ℝ)| (Real.exp (max 1 (Real.log fa) ^ (1 / (1 - κ))))), ?_⟩
  intro x hx X hXK ξ γ hB hξ hγ D1 D2 hR
  have hxe : xe ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx30 : (2 : ℝ) ^ (30 : ℕ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxν : |(ν : ℝ)| ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxs : Real.exp (max 1 (Real.log fa) ^ (1 / (1 - κ))) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  unfold Cof2Plan.BandHyp at hB
  unfold Cof2T3.RectOK at hR
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hR
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx30
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx30
  have hx4 : (4 : ℝ) ≤ x := le_trans (by norm_num) hx30
  have h30 : (2 : ℝ) ≤ x ^ (1 / 30 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hx30 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have h56 : x ^ (1 / 6 : ℝ) ≤ x ^ (1 / 5 : ℝ) / 2 := by
    have hsplit : x ^ (1 / 5 : ℝ) = x ^ (1 / 6 : ℝ) * x ^ (1 / 30 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    rw [hsplit]
    have : 0 ≤ x ^ (1 / 6 : ℝ) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have hU1 : (1 : ℝ) ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hD1pos : 0 < D1 := by linarith
  have hD2pos : 0 < D2 := by linarith
  have h45 : x ^ (1 / 5 : ℝ) * x ^ (4 / 5 : ℝ) = x := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hsm : ∀ p ∈ fa.primeFactors, (p : ℝ) ≤ Rough.Zc x κ := by
    intro p hp
    have hpfa : p ≤ fa := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hT0pos : (0 : ℝ) < max 1 (Real.log fa) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hlogx : max 1 (Real.log fa) ^ (1 / (1 - κ)) ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hxs
      rwa [Real.log_exp] at h
    have h1 : max 1 (Real.log fa) ≤ Real.log x ^ (1 - κ) := by
      have h2 : (max 1 (Real.log fa) ^ (1 / (1 - κ))) ^ (1 - κ) ≤ Real.log x ^ (1 - κ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hT0pos.le _) hlogx (by linarith)
      rwa [← Real.rpow_mul hT0pos.le, one_div_mul_cancel (sub_pos.mpr hκ1).ne', Real.rpow_one] at h2
    have h3 : Real.log fa ≤ Real.log x ^ (1 - κ) := le_trans (le_max_right _ _) h1
    calc (p : ℝ) ≤ fa := by exact_mod_cast hpfa
      _ = Real.exp (Real.log fa) := (Real.exp_log hfaR).symm
      _ ≤ Real.exp (Real.log x ^ (1 - κ)) := Real.exp_le_exp.mpr h3
      _ = Rough.Zc x κ := rfl
  have hνx : -(ν : ℝ) ≤ x := le_trans (neg_le_abs _) hxν
  rw [rect_eq X ξ γ fa ν x κ D1 D2 hfa hsm hxpos.le hνx hD1pos hR2 hR3]
  have hM : x ^ (1 / 6 : ℝ) ≤ (fa : ℝ) * D1 := by
    have h1 : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
    nlinarith
  have hN : x ^ (1 / 6 : ℝ) ≤ x / D1 := by
    have h1 : x ^ (1 / 5 : ℝ) / 2 ≤ x / D1 := by
      rw [le_div_iff₀ hD1pos]
      have h2 : 0 ≤ x ^ (1 / 5 : ℝ) := Real.rpow_nonneg hxpos.le _
      nlinarith
    linarith
  have hMN : (fa : ℝ) * D1 * (x / D1) ≤ (fa : ℝ) * x := by
    rw [show (fa : ℝ) * D1 * (x / D1) = (fa : ℝ) * x by field_simp]
  have hγ' : ∀ h : ℤ, ‖(fun h : ℤ => γ h.toNat) h‖ ≤ 1 := fun h => hγ _
  have hAdm : ArcsAL.Adm x κ ((fa : ℝ) * D1) (alpha x κ fa D1 D2) := by
    refine ⟨0, (fa : ℝ) * D1, (fa : ℝ) * D2, fun s => if s = fa then 1 else 0,
      by rw [abs_zero]; exact hxpos.le, le_rfl, mul_le_mul_of_nonneg_left hR2.le hfaR.le,
      by nlinarith, ?_, fun m => rfl⟩
    intro n
    show ‖(if n = fa then (1 : ℂ) else 0)‖ ≤ 1
    split_ifs <;> simp
  have hβs : ∀ s : ℤ, beta x κ D1 D2 s ≠ 0 → x / D1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 * (x / D1) ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s := by
    intro s hs
    obtain ⟨h1, h2⟩ := beta_supp hs
    have hr := beta_rough hs
    have hspos : (0 : ℤ) < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (div_nonneg hxpos.le hD1pos.le) h1
      exact_mod_cast this
    refine ⟨h1, ?_, ?_⟩
    · have h3 : 2 * x / D2 ≤ 2 * (x / D1) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hD1pos hR2.le
      linarith
    · intro p hp hpZ hdvd
      have hdvd' : p ∣ s.toNat := by
        have h4 : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hspos.le
        rw [← h4] at hdvd
        exact Int.natCast_dvd_natCast.mp hdvd
      have hmem : p ∈ s.toNat.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd', by omega⟩
      have h5 : Rough.Zc x κ < (p : ℝ) := hr p hmem
      exact absurd hpZ (not_le.mpr h5)
  have hlogx2 : 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity) hx30
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hβb : ∀ s : ℤ, ‖beta x κ D1 D2 s‖ ≤ Real.log x ^ (2 : ℝ) := by
    intro s
    by_cases hs : beta x κ D1 D2 s = 0
    · rw [hs, norm_zero]; exact Real.rpow_nonneg (by linarith) _
    obtain ⟨h1, h2⟩ := beta_supp hs
    have hspos : (0 : ℤ) < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (div_nonneg hxpos.le hD1pos.le) h1
      exact_mod_cast this
    have hc : ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hspos.le]
    have hval : beta x κ D1 D2 s =
        ((Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * ArcsMS.RZ (Rough.Zc x κ) s.toNat : ℝ) : ℂ) := by
      unfold beta; rw [if_pos ⟨h1, h2⟩]
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    have hc0 := cU_nonneg (x ^ (1 / 5 : ℝ)) s.toNat
    have hr0 := RZ_nonneg (Rough.Zc x κ) s.toNat
    have hr1 := RZ_le_one (Rough.Zc x κ) s.toNat
    rw [abs_of_nonneg (mul_nonneg hc0 hr0)]
    have hcl := cU_le_log (x ^ (1 / 5 : ℝ)) s.toNat
    have hks : ((s.toNat : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [hc]
      have h3 : 2 * x / D2 ≤ 4 * x := by
        rw [div_le_iff₀ hD2pos]
        have h7 : (1 : ℝ) / 2 ≤ D2 := by linarith
        have h8 : 4 * x * (1 / 2) ≤ 4 * x * D2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        linarith
      have h9 : 4 * x ≤ x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx4 hxpos.le
      linarith
    have hpos : (0 : ℝ) < ((s.toNat : ℕ) : ℝ) := by rw [hc]; exact_mod_cast hspos
    have hlog : Real.log ((s.toNat : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
      have h4 := Real.log_le_log hpos hks
      rw [Real.log_pow] at h4
      rw [Real.rpow_two]
      push_cast at h4
      have h6 : 2 * Real.log x ≤ Real.log x ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlogx2 (by linarith)
      linarith
    calc Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * ArcsMS.RZ (Rough.Zc x κ) s.toNat
        ≤ Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * 1 := mul_le_mul_of_nonneg_left hr1 hc0
      _ = Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat := mul_one _
      _ ≤ Real.log ((s.toNat : ℕ) : ℝ) := hcl
      _ ≤ Real.log x ^ (2 : ℝ) := hlog
  exact hE3 x hxe X hXK ((fa : ℝ) * D1) (x / D1) (fun h => γ h.toNat) ξ (alpha x κ fa D1 D2)
    (beta x κ D1 D2) hB1 hB2 hB3 hB4 hM hN hMN hγ' hξ hAdm hβs hβb

end Cof2T3RectProof

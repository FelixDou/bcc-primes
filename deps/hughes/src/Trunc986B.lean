import Trunc986A

/-! Helper lemmas for `CofTypeI959.Truncation`: the two fourth moments over
`(⌊x⌋, ⌊2x⌋]` and the Rankin count at `Z = exp(L^{1-κ})`, `E = x^{1/100}`, `σ = 1/log Z`. -/

open Finset ArcsAL

namespace Trunc986

/-- `M (1 + log M)^k ≤ R (1 + log R)^k` for a natural `M ≤ R`, `1 ≤ R`. -/
theorem nat_log_mono (M : ℕ) (R : ℝ) (k : ℕ) (hMR : (M : ℝ) ≤ R) (hR : 1 ≤ R) :
    (M : ℝ) * (1 + Real.log M) ^ k ≤ R * (1 + Real.log R) ^ k := by
  have hlog : Real.log M ≤ Real.log R := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hR
    · exact Real.log_le_log (by exact_mod_cast h) hMR
  have h0 : 0 ≤ 1 + Real.log M := by linarith [Real.log_natCast_nonneg M]
  have h1 : (1 + Real.log M) ^ k ≤ (1 + Real.log R) ^ k :=
    pow_le_pow_left₀ h0 (by linarith) k
  exact mul_le_mul hMR h1 (pow_nonneg h0 k) (by linarith)

/-- Every `n ∈ (⌊x⌋, ⌊2x⌋]` has `𝔞 n + ν ≥ 1` once `x ≥ |ν| + 1`. -/
theorem affine_pos (fa : ℕ) (ν : ℤ) (x : ℝ) (hfa : 1 ≤ fa) (hx : (|ν| : ℝ) + 1 ≤ x)
    (n : ℕ) (hn : n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊) : (1 : ℤ) ≤ (fa : ℤ) * n + ν := by
  have h1 : ⌊x⌋₊ < n := (Finset.mem_Ioc.mp hn).1
  have h2 : x < (n : ℝ) := by
    have h3 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h4 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have h5 : ((|ν| + 1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
  have h6 : |ν| + 1 < (n : ℤ) := by exact_mod_cast h5
  have h7 : (n : ℤ) ≤ (fa : ℤ) * n := by
    have : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
    nlinarith [Int.natCast_nonneg n]
  have h8 : -|ν| ≤ ν := neg_abs_le ν
  linarith

/-- `∑_{⌊x⌋ < n ≤ ⌊2x⌋} τ_3(n)^4 ≤ 2x (1 + log 2x)^80` (from HigherMoments clause 3). -/
theorem tau3_moment (hST : CofTypeI959.SummatoryTau) (hHM : CofTypeI959.HigherMoments)
    (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (TypeI.tau 3 n : ℝ) ^ 4) ≤
      2 * x * (1 + Real.log (2 * x)) ^ 80 := by
  have hsub : Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ⊆ Ioc 0 ⌊2 * x⌋₊ := Finset.Ioc_subset_Ioc_left (Nat.zero_le _)
  calc (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (TypeI.tau 3 n : ℝ) ^ 4)
        ≤ ∑ n ∈ Ioc 0 ⌊2 * x⌋₊, (TypeI.tau 3 n : ℝ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    _ ≤ (⌊2 * x⌋₊ : ℝ) * (1 + Real.log ⌊2 * x⌋₊) ^ 80 := ((hHM.2.2 hST) ⌊2 * x⌋₊).1
    _ ≤ 2 * x * (1 + Real.log (2 * x)) ^ 80 :=
          nat_log_mono _ _ 80 (Nat.floor_le (by linarith)) (by linarith)

/-- `∑_{⌊x⌋ < n ≤ ⌊2x⌋} τ(𝔞 n + ν)^4 ≤ 3𝔞x (1 + log 3𝔞x)^15` once `x ≥ |ν| + 1`. -/
theorem div_moment (hST : CofTypeI959.SummatoryTau) (hHM : CofTypeI959.HigherMoments)
    (fa : ℕ) (ν : ℤ) (x : ℝ) (hfa : 1 ≤ fa) (hx : (|ν| : ℝ) + 1 ≤ x) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (((((fa : ℤ) * n + ν).toNat).divisors.card : ℝ)) ^ 4) ≤
      3 * fa * x * (1 + Real.log (3 * fa * x)) ^ 15 := by
  set S := Ioc ⌊x⌋₊ ⌊2 * x⌋₊ with hS
  set Nf : ℕ → ℕ := fun n => ((fa : ℤ) * n + ν).toNat with hNf
  set M : ℕ := ((fa : ℤ) * ⌊2 * x⌋₊ + ν).toNat with hM
  have hpos : ∀ n ∈ S, (1 : ℤ) ≤ (fa : ℤ) * n + ν := fun n hn => affine_pos fa ν x hfa hx n hn
  have hfa0 : (0 : ℤ) < fa := by exact_mod_cast hfa
  have hinj : Set.InjOn Nf S := by
    intro n1 hn1 n2 hn2 h
    have e1 := hpos n1 hn1
    have e2 := hpos n2 hn2
    simp only [hNf] at h
    have h' : (fa : ℤ) * n1 + ν = (fa : ℤ) * n2 + ν := by omega
    have h'' : (fa : ℤ) * n1 = (fa : ℤ) * n2 := by linarith
    have := mul_left_cancel₀ hfa0.ne' h''
    exact_mod_cast this
  have himg : S.image Nf ⊆ Ioc 0 M := by
    intro N hN
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hN
    have e1 := hpos n hn
    have hn2 : n ≤ ⌊2 * x⌋₊ := (Finset.mem_Ioc.mp hn).2
    have e2 : (fa : ℤ) * n + ν ≤ (fa : ℤ) * ⌊2 * x⌋₊ + ν := by
      have : (n : ℤ) ≤ (⌊2 * x⌋₊ : ℤ) := by exact_mod_cast hn2
      nlinarith
    rw [Finset.mem_Ioc]
    constructor
    · simp only [hNf]; omega
    · simp only [hNf, hM]; omega
  have hMle : (M : ℝ) ≤ 3 * fa * x := by
    have hx0 : 0 ≤ x := by linarith [abs_nonneg (ν : ℝ)]
    have hfl : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
    have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
    have hν : (ν : ℝ) ≤ |(ν : ℝ)| := le_abs_self (ν : ℝ)
    have hp1 : (fa : ℝ) * ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ (fa : ℝ) * (2 * x) :=
      mul_le_mul_of_nonneg_left hfl (by linarith)
    have hp2 : x ≤ (fa : ℝ) * x := by nlinarith
    have hz : (((fa : ℤ) * ⌊2 * x⌋₊ + ν : ℤ) : ℝ) ≤ 3 * fa * x := by
      push_cast
      linarith
    have hM' : ((M : ℤ) : ℝ) = max (((fa : ℤ) * ⌊2 * x⌋₊ + ν : ℤ) : ℝ) 0 := by
      rw [hM, Int.toNat_eq_max]
      push_cast
      rfl
    have : (M : ℝ) = ((M : ℤ) : ℝ) := by norm_cast
    rw [this, hM']
    exact max_le hz (by positivity)
  have h3fx : (1 : ℝ) ≤ 3 * fa * x := by
    have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
    nlinarith [abs_nonneg (ν : ℝ)]
  calc (∑ n ∈ S, (((Nf n).divisors.card : ℝ)) ^ 4)
        = ∑ N ∈ S.image Nf, ((N.divisors.card : ℝ)) ^ 4 :=
          (Finset.sum_image (f := fun N : ℕ => ((N.divisors.card : ℝ)) ^ 4) hinj).symm
    _ ≤ ∑ N ∈ Ioc 0 M, ((N.divisors.card : ℝ)) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun n _ _ => by positivity)
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 15 := ((hHM.2.2 hST) M).2
    _ ≤ 3 * fa * x * (1 + Real.log (3 * fa * x)) ^ 15 := nat_log_mono _ _ 15 hMle h3fx

/-- The exceptional set: `#{⌊x⌋ < n ≤ ⌊2x⌋ : x^{1/100} < s(n)} ≤ 2x e^{-L^κ/100} C3 L^{1-κ}`,
by Rankin's trick with `σ = 1/log Z` and PrimeBounds clause 3. -/
theorem card_T (C3 : ℝ)
    (hC3 : ∀ Z : ℝ, Real.exp 4 ≤ Z →
      ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + 1 / Real.log Z))⁻¹ ≤
        C3 * Real.log Z)
    (κ x : ℝ) (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (hu : 4 ≤ Real.log x ^ (1 - κ)) :
    (((Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n => x ^ (1 / 100 : ℝ) < (sPart (Rough.Zc x κ) n : ℝ))).card : ℝ) ≤
      2 * x * Real.exp (-(Real.log x ^ κ) / 100) * (C3 * Real.log x ^ (1 - κ)) := by
  set L := Real.log x with hLdef
  set u := L ^ (1 - κ) with hudef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hlogZ : Real.log (Rough.Zc x κ) = u := by
    unfold Rough.Zc
    rw [Real.log_exp]
  have hZ4 : Real.exp 4 ≤ Rough.Zc x κ := by
    unfold Rough.Zc
    exact Real.exp_le_exp.mpr hu
  set σ := 1 / Real.log (Rough.Zc x κ) with hσdef
  have hσ : σ = 1 / u := by rw [hσdef, hlogZ]
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ < 1 := by
    rw [hσ, div_lt_one (by linarith)]
    linarith
  have hE : 0 < x ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsub : Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ⊆ Ioc 0 ⌊2 * x⌋₊ := Finset.Ioc_subset_Ioc_left (Nat.zero_le _)
  have hR := rankin (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) (2 * x) σ hσ0 hσ1 hE (by linarith)
    (Ioc ⌊x⌋₊ ⌊2 * x⌋₊) hsub
  -- the factor `E^{-σ}` is `exp(-L^κ/100)`
  have hLk : L ^ κ * u = L := by
    rw [hudef, ← Real.rpow_add hL0]
    simp
  have hEs : (x ^ (1 / 100 : ℝ)) ^ (-σ) = Real.exp (-(L ^ κ) / 100) := by
    rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0, hσ]
    congr 1
    have hu0 : u ≠ 0 := by positivity
    rw [← hLdef]
    field_simp
    linarith [hLk]
  have hP := hC3 (Rough.Zc x κ) hZ4
  rw [hlogZ] at hP
  rw [← hσ] at hP
  rw [hEs] at hR
  have hc : 0 ≤ 2 * x * Real.exp (-(L ^ κ) / 100) := by positivity
  calc _ ≤ 2 * x * Real.exp (-(L ^ κ) / 100) *
        ∏ p ∈ (Icc 1 ⌊Rough.Zc x κ⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 + σ))⁻¹ := hR
    _ ≤ 2 * x * Real.exp (-(L ^ κ) / 100) * (C3 * u) := mul_le_mul_of_nonneg_left hP hc

end Trunc986

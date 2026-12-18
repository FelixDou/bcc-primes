import Cof2T3

/-! Helpers for the local proof of `Cof2T3.T3Rect` (n87): smooth/rough parts, the coefficient
adapter `alpha`, `beta`, and the exact identity `RectSum = EngSum`. Fresh namespace `Cof2T3RectProof`. -/

namespace Cof2T3RectProof

open Finset

/-- (S1) the smooth part divides `n`. -/
theorem sPart_dvd (Z : ℝ) (n : ℕ) : ArcsAL.sPart Z n ∣ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact dvd_zero _
  · unfold ArcsAL.sPart
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization h.ne']
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- (S2) the rough part has no prime factor `≤ Z`. -/
theorem not_dvd_rPart (Z : ℝ) (n : ℕ) (hn : n ≠ 0) (p : ℕ) (hp : p.Prime) (hpZ : (p : ℝ) ≤ Z) :
    ¬ p ∣ ArcsAL.rPart Z n := by
  intro hdvd
  have hs := sPart_dvd Z n
  have hsr : ArcsAL.sPart Z n * ArcsAL.rPart Z n = n := by
    unfold ArcsAL.rPart; exact Nat.mul_div_cancel' hs
  have hpn : p ∣ n := by
    rw [← hsr]; exact Dvd.dvd.mul_left hdvd _
  have h1 : p ^ n.factorization p ∣ ArcsAL.sPart Z n := by
    unfold ArcsAL.sPart
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpZ⟩
  have h2 : p ^ (n.factorization p + 1) ∣ n := by
    have h3 := Nat.mul_dvd_mul h1 hdvd
    rw [hsr, ← pow_succ] at h3
    exact h3
  exact Nat.pow_succ_factorization_not_dvd hn hp h2

/-- (S3) a `Z`-smooth `f` times a `Z`-rough `d` has smooth part `f`. -/
theorem sPart_mul_rough (Z : ℝ) (f d : ℕ) (hf : f ≠ 0) (hd : d ≠ 0)
    (hfs : ∀ p ∈ f.primeFactors, (p : ℝ) ≤ Z) (hdr : ∀ p ∈ d.primeFactors, Z < (p : ℝ)) :
    ArcsAL.sPart Z (f * d) = f := by
  unfold ArcsAL.sPart
  have hfilter : (f * d).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z) = f.primeFactors := by
    ext p
    rw [Finset.mem_filter, Nat.primeFactors_mul hf hd, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hpZ⟩
      · exact h
      · exact absurd hpZ (not_le.mpr (hdr p h))
    · intro h
      exact ⟨Or.inl h, hfs p h⟩
  rw [hfilter]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hf]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_mul hf hd, Finsupp.add_apply]
  have : d.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpd
    have hp' := Nat.prime_of_mem_primeFactors hp
    have := hdr p (Nat.mem_primeFactors.mpr ⟨hp', hpd, hd⟩)
    exact absurd (hfs p hp) (not_le.mpr this)
  rw [this, add_zero]

theorem cU_nonneg (U : ℝ) (k : ℕ) : 0 ≤ Cof2Plan.cU U k := by
  unfold Cof2Plan.cU
  apply Finset.sum_nonneg
  intro l _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem cU_le_log (U : ℝ) (k : ℕ) : Cof2Plan.cU U k ≤ Real.log k := by
  unfold Cof2Plan.cU
  rw [← ArithmeticFunction.vonMangoldt_sum]
  apply Finset.sum_le_sum
  intro l _
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem RZ_nonneg (Z : ℝ) (n : ℕ) : 0 ≤ ArcsMS.RZ Z n := by
  unfold ArcsMS.RZ; split_ifs <;> norm_num

theorem RZ_le_one (Z : ℝ) (n : ℕ) : ArcsMS.RZ Z n ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> norm_num

/-- The engine's `α`: the right side of `ArcsAL.Adm` with `v = 0`, `M1 = 𝔞D1`, `M2 = 𝔞D2`, `g0 = 1_{𝔞}`. -/
noncomputable def alpha (x κ : ℝ) (fa : ℕ) (D1 D2 : ℝ) (m : ℤ) : ℂ :=
  if (fa : ℝ) * D1 < (m : ℝ) ∧ (m : ℝ) ≤ (fa : ℝ) * D2 then
    (m : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I) *
      (if ArcsAL.sPart (Rough.Zc x κ) m.toNat = fa then (1 : ℂ) else 0) *
      ((ArithmeticFunction.moebius (ArcsAL.rPart (Rough.Zc x κ) m.toNat) : ℤ) : ℂ) *
      (if x ^ (1 / 5 : ℝ) < (ArcsAL.rPart (Rough.Zc x κ) m.toNat : ℝ) then 1 else 0)
  else 0

/-- The engine's `β`: `c_U(k) R_Z(k)` on `(x/D1, 2x/D2]`. -/
noncomputable def beta (x κ D1 D2 : ℝ) (s : ℤ) : ℂ :=
  if x / D1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 * x / D2 then
    ((Cof2Plan.cU (x ^ (1 / 5 : ℝ)) s.toNat * ArcsMS.RZ (Rough.Zc x κ) s.toNat : ℝ) : ℂ)
  else 0

open Classical in
/-- The summand of `EngSum` at the tuple `a`, with the weight `sig ξ (aval a)` multiplied in. -/
noncomputable def Gf (X : Dirty.Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (x κ : ℝ) (fa : ℕ) (D1 D2 : ℝ)
    (a : EngineEnd.Tup X) (m kk : ℤ) : ℂ :=
  EngineEnd.sig ξ (EngineEnd.aval a) *
    (if ((EngineEnd.aval a : ℕ) : ℤ) ∣ m * kk + ν then
      γ ((m * kk + ν) / ((EngineEnd.aval a : ℕ) : ℤ)).toNat * alpha x κ fa D1 D2 m * beta x κ D1 D2 kk
    else 0)

theorem Gf_alpha_zero (X : Dirty.Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (x κ : ℝ) (fa : ℕ) (D1 D2 : ℝ)
    (a : EngineEnd.Tup X) (m kk : ℤ) (h : alpha x κ fa D1 D2 m = 0) :
    Gf X ξ γ ν x κ fa D1 D2 a m kk = 0 := by
  unfold Gf; rw [h]; simp

theorem Gf_beta_zero (X : Dirty.Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (x κ : ℝ) (fa : ℕ) (D1 D2 : ℝ)
    (a : EngineEnd.Tup X) (m kk : ℤ) (h : beta x κ D1 D2 kk = 0) :
    Gf X ξ γ ν x κ fa D1 D2 a m kk = 0 := by
  unfold Gf; rw [h]; simp

theorem beta_supp {x κ D1 D2 : ℝ} {s : ℤ} (h : beta x κ D1 D2 s ≠ 0) :
    x / D1 < (s : ℝ) ∧ (s : ℝ) ≤ 2 * x / D2 := by
  unfold beta at h
  by_contra hc
  exact h (if_neg hc)

theorem beta_rough {x κ D1 D2 : ℝ} {s : ℤ} (h : beta x κ D1 D2 s ≠ 0) :
    ∀ q ∈ s.toNat.primeFactors, Rough.Zc x κ < (q : ℝ) := by
  by_contra hc
  apply h
  unfold beta
  have h0 : ArcsMS.RZ (Rough.Zc x κ) s.toNat = 0 := by unfold ArcsMS.RZ; rw [if_neg hc]
  rw [h0]; simp

theorem alpha_supp {x κ : ℝ} {fa : ℕ} {D1 D2 : ℝ} {m : ℤ} (h : alpha x κ fa D1 D2 m ≠ 0) :
    ((fa : ℝ) * D1 < (m : ℝ) ∧ (m : ℝ) ≤ (fa : ℝ) * D2) ∧ ArcsAL.sPart (Rough.Zc x κ) m.toNat = fa := by
  unfold alpha at h
  by_cases h1 : (fa : ℝ) * D1 < (m : ℝ) ∧ (m : ℝ) ≤ (fa : ℝ) * D2
  · refine ⟨h1, ?_⟩
    by_contra h2
    rw [if_pos h1, if_neg h2] at h
    apply h; ring
  · exact absurd (if_neg h1) h

end Cof2T3RectProof

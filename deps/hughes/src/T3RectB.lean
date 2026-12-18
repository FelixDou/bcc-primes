import T3RectA

/-! The exact identity `RectSum = EngSum` for the T3Rect adapter (n87). -/

namespace Cof2T3RectProof

open Finset

/-- Pointwise: the `(d, k)` term of `RectSum` at the tuple `a` equals the engine summand at `(𝔞d, k)`. -/
theorem pt (X : Dirty.Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ D1 D2 : ℝ) (a : EngineEnd.Tup X) (d k : ℕ)
    (hfa : 1 ≤ fa) (hsm : ∀ p ∈ fa.primeFactors, (p : ℝ) ≤ Rough.Zc x κ)
    (hd1 : 1 ≤ d) (hdD : D1 < (d : ℝ) ∧ (d : ℝ) ≤ D2) (hkD : x / D1 < (k : ℝ) ∧ (k : ℝ) ≤ 2 * x / D2)
    (hq : 0 ≤ (fa : ℤ) * ((d * k : ℕ) : ℤ) + ν) :
    ((Cof2T3.coef x κ d k : ℝ) : ℂ) *
      (if TypeI.av a ∣ ((fa : ℤ) * ((d * k : ℕ) : ℤ) + ν).toNat then
        EngineEnd.sig ξ (TypeI.av a) * γ (((fa : ℤ) * ((d * k : ℕ) : ℤ) + ν).toNat / TypeI.av a) else 0) =
      Gf X ξ γ ν x κ fa D1 D2 a ((fa : ℤ) * (d : ℤ)) (k : ℤ) := by
  have hfa0 : fa ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  have hfapos : (0 : ℝ) < fa := by exact_mod_cast Nat.pos_of_ne_zero hfa0
  have hfd : ((fa : ℤ) * (d : ℤ)).toNat = fa * d := by
    rw [show ((fa : ℤ) * (d : ℤ)) = ((fa * d : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hcond : (fa : ℝ) * D1 < (((fa : ℤ) * (d : ℤ) : ℤ) : ℝ) ∧
      (((fa : ℤ) * (d : ℤ) : ℤ) : ℝ) ≤ (fa : ℝ) * D2 := by
    push_cast
    exact ⟨mul_lt_mul_of_pos_left hdD.1 hfapos, mul_le_mul_of_nonneg_left hdD.2 hfapos.le⟩
  have hbeta : beta x κ D1 D2 (k : ℤ) =
      ((Cof2Plan.cU (x ^ (1 / 5 : ℝ)) k * ArcsMS.RZ (Rough.Zc x κ) k : ℝ) : ℂ) := by
    unfold beta
    rw [if_pos (by push_cast; exact hkD), Int.toNat_natCast]
  have halpha : alpha x κ fa D1 D2 ((fa : ℤ) * (d : ℤ)) =
      (if ArcsAL.sPart (Rough.Zc x κ) (fa * d) = fa then (1 : ℂ) else 0) *
        ((ArithmeticFunction.moebius (ArcsAL.rPart (Rough.Zc x κ) (fa * d)) : ℤ) : ℂ) *
        (if x ^ (1 / 5 : ℝ) < (ArcsAL.rPart (Rough.Zc x κ) (fa * d) : ℝ) then 1 else 0) := by
    unfold alpha
    rw [if_pos hcond, hfd, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, one_mul]
  unfold Gf
  rw [show ((fa : ℤ) * (d : ℤ)) * (k : ℤ) + ν = (fa : ℤ) * ((d * k : ℕ) : ℤ) + ν by push_cast; ring]
  rw [hbeta, halpha]
  generalize (fa : ℤ) * ((d * k : ℕ) : ℤ) + ν = Q at hq ⊢
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, Q = (N : ℤ) := ⟨Q.toNat, (Int.toNat_of_nonneg hq).symm⟩
  rw [Int.toNat_natCast]
  have hav : TypeI.av a = EngineEnd.aval a := rfl
  rw [hav]
  unfold Cof2T3.coef
  by_cases hs : ArcsAL.sPart (Rough.Zc x κ) (fa * d) = fa
  · have hrp : ArcsAL.rPart (Rough.Zc x κ) (fa * d) = d := by
      unfold ArcsAL.rPart; rw [hs]; exact Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hfa0)
    have hrough : ∀ p ∈ d.primeFactors, Rough.Zc x κ < (p : ℝ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      by_contra hle
      have h1 := not_dvd_rPart (Rough.Zc x κ) (fa * d) (Nat.mul_ne_zero hfa0 hd0) p hpp (not_lt.mp hle)
      rw [hrp] at h1
      exact h1 (Nat.dvd_of_mem_primeFactors hp)
    have hRZ : ArcsMS.RZ (Rough.Zc x κ) d = 1 := by unfold ArcsMS.RZ; rw [if_pos hrough]
    rw [if_pos hs, hrp, hRZ]
    unfold Cof2Plan.mu
    by_cases hdiv : EngineEnd.aval a ∣ N
    · rw [if_pos hdiv, if_pos (Int.natCast_dvd_natCast.mpr hdiv), ← Int.natCast_div, Int.toNat_natCast]
      split_ifs <;> push_cast <;> ring
    · rw [if_neg hdiv, if_neg (fun h' => hdiv (Int.natCast_dvd_natCast.mp h'))]
      ring
  · have hRZ : ArcsMS.RZ (Rough.Zc x κ) d = 0 := by
      unfold ArcsMS.RZ
      rw [if_neg]
      intro hrough
      exact hs (sPart_mul_rough (Rough.Zc x κ) fa d hfa0 hd0 hsm hrough)
    rw [if_neg hs, hRZ]
    simp

/-- The reindexing `m = 𝔞d`, `kk = k` at a fixed tuple `a`. -/
theorem bij_step (X : Dirty.Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ D1 D2 : ℝ) (a : EngineEnd.Tup X)
    (hfa : 1 ≤ fa) (hx : 0 ≤ x) (hD1 : 0 < D1) (hD12 : D1 < D2) (hD2 : D2 ≤ 2 * D1) :
    ∑ d ∈ (Icc 1 ⌊D2⌋₊).filter (fun d : ℕ => D1 < (d : ℝ)),
      ∑ k ∈ (Icc 1 ⌊2 * x / D2⌋₊).filter (fun k : ℕ => x / D1 < (k : ℝ)),
        Gf X ξ γ ν x κ fa D1 D2 a ((fa : ℤ) * (d : ℤ)) (k : ℤ) =
    ∑ m ∈ Icc (1 : ℤ) ⌊2 * ((fa : ℝ) * D1)⌋, ∑ kk ∈ Icc (1 : ℤ) ⌊2 * (x / D1)⌋,
        Gf X ξ γ ν x κ fa D1 D2 a m kk := by
  have hfa0 : fa ≠ 0 := by omega
  have hfapos : (0 : ℝ) < fa := by exact_mod_cast Nat.pos_of_ne_zero hfa0
  have hD2pos : 0 < D2 := lt_trans hD1 hD12
  have inner : ∀ m : ℤ,
      ∑ k ∈ (Icc 1 ⌊2 * x / D2⌋₊).filter (fun k : ℕ => x / D1 < (k : ℝ)),
        Gf X ξ γ ν x κ fa D1 D2 a m (k : ℤ) =
      ∑ kk ∈ Icc (1 : ℤ) ⌊2 * (x / D1)⌋, Gf X ξ γ ν x κ fa D1 D2 a m kk := by
    intro m
    apply Finset.sum_bij_ne_zero (fun (k : ℕ) _ _ => (k : ℤ))
    · intro k hk _
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      refine ⟨by exact_mod_cast hk.1.1, ?_⟩
      apply Int.le_floor.mpr
      have h1 : (k : ℝ) ≤ 2 * x / D2 :=
        le_trans (by exact_mod_cast hk.1.2) (Nat.floor_le (by positivity))
      have h2 : 2 * x / D2 ≤ 2 * (x / D1) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hD1 hD12.le
      push_cast
      linarith
    · intro k1 _ _ k2 _ _ h
      exact_mod_cast h
    · intro kk _ hne
      have hb : beta x κ D1 D2 kk ≠ 0 := fun h0 => hne (Gf_beta_zero X ξ γ ν x κ fa D1 D2 a m kk h0)
      obtain ⟨h1, h2⟩ := beta_supp hb
      have hxD : 0 ≤ x / D1 := div_nonneg hx hD1.le
      have hkpos : (0 : ℤ) < kk := by
        have : (0 : ℝ) < (kk : ℝ) := lt_of_le_of_lt hxD h1
        exact_mod_cast this
      have hc : ((kk.toNat : ℕ) : ℝ) = (kk : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hkpos.le]
      refine ⟨kk.toNat, ?_, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, by rw [hc]; exact h1⟩
        apply Nat.le_floor
        rw [hc]; exact h2
      · rw [Int.toNat_of_nonneg hkpos.le]; exact hne
      · exact Int.toNat_of_nonneg hkpos.le
    · intro k _ _; rfl
  refine (Finset.sum_congr rfl (fun d _ => inner _)).trans ?_
  apply Finset.sum_bij_ne_zero (fun (d : ℕ) _ _ => (fa : ℤ) * (d : ℤ))
  · intro d hd _
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_Icc]
    constructor
    · have h1 : (1 : ℤ) ≤ (fa : ℤ) := by exact_mod_cast hfa
      have h2 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd.1.1
      nlinarith
    · apply Int.le_floor.mpr
      have h1 : (d : ℝ) ≤ D2 := le_trans (by exact_mod_cast hd.1.2) (Nat.floor_le hD2pos.le)
      push_cast
      nlinarith
  · intro d1 _ _ d2 _ _ h
    have := mul_left_cancel₀ (show (fa : ℤ) ≠ 0 by exact_mod_cast hfa0) h
    exact_mod_cast this
  · intro m _ hne
    obtain ⟨kk, _, hkk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have ha : alpha x κ fa D1 D2 m ≠ 0 := fun h0 => hkk (Gf_alpha_zero X ξ γ ν x κ fa D1 D2 a m kk h0)
    obtain ⟨⟨h1, h2⟩, hs⟩ := alpha_supp ha
    have hmpos : (0 : ℤ) < m := by
      have : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by positivity) h1
      exact_mod_cast this
    have hnm : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hmpos.le
    have hn0 : m.toNat ≠ 0 := by omega
    have hdvd := sPart_dvd (Rough.Zc x κ) m.toNat
    rw [hs] at hdvd
    obtain ⟨d, hd⟩ := hdvd
    have hmd : (fa : ℤ) * (d : ℤ) = m := by rw [← hnm, hd]; push_cast; ring
    refine ⟨d, ?_, ?_, hmd⟩
    · have hmr : (m : ℝ) = (fa : ℝ) * (d : ℝ) := by
        rw [← hmd]; push_cast; ring
      rw [hmr] at h1 h2
      have hdD1 : D1 < (d : ℝ) := lt_of_mul_lt_mul_left h1 hfapos.le
      have hdD2 : (d : ℝ) ≤ D2 := le_of_mul_le_mul_left h2 hfapos
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, Nat.le_floor hdD2⟩, hdD1⟩
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero] at hd; exact absurd hd hn0
      · exact h0
    · rw [hmd]; exact hne
  · intro d _ _; rfl

/-- `RectSum = EngSum` with `M = 𝔞D1`, `N = x/D1`, `γ' = γ ∘ toNat`, `α = alpha`, `β = beta`. -/
theorem rect_eq (X : Dirty.Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ D1 D2 : ℝ)
    (hfa : 1 ≤ fa) (hsm : ∀ p ∈ fa.primeFactors, (p : ℝ) ≤ Rough.Zc x κ)
    (hx : 0 ≤ x) (hν : -(ν : ℝ) ≤ x) (hD1 : 0 < D1) (hD12 : D1 < D2) (hD2 : D2 ≤ 2 * D1) :
    Cof2T3.RectSum X ξ γ fa ν x κ D1 D2 =
      EngineAsm.EngSum X ν ((fa : ℝ) * D1) (x / D1) (fun h => γ h.toNat) ξ (alpha x κ fa D1 D2)
        (beta x κ D1 D2) := by
  have hD2pos : 0 < D2 := lt_trans hD1 hD12
  have e1 : Cof2T3.RectSum X ξ γ fa ν x κ D1 D2 =
      ∑ d ∈ (Icc 1 ⌊D2⌋₊).filter (fun d : ℕ => D1 < (d : ℝ)),
        ∑ k ∈ (Icc 1 ⌊2 * x / D2⌋₊).filter (fun k : ℕ => x / D1 < (k : ℝ)),
          ∑ a : EngineEnd.Tup X, Gf X ξ γ ν x κ fa D1 D2 a ((fa : ℤ) * (d : ℤ)) (k : ℤ) := by
    unfold Cof2T3.RectSum
    refine Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun k hk => ?_))
    unfold Cof2T3.term TypeI.Fb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mem_filter, Finset.mem_Icc] at hd hk
    have hdD : D1 < (d : ℝ) ∧ (d : ℝ) ≤ D2 :=
      ⟨hd.2, le_trans (by exact_mod_cast hd.1.2) (Nat.floor_le hD2pos.le)⟩
    have hkD : x / D1 < (k : ℝ) ∧ (k : ℝ) ≤ 2 * x / D2 :=
      ⟨hk.2, le_trans (by exact_mod_cast hk.1.2) (Nat.floor_le (by positivity))⟩
    have hq : 0 ≤ (fa : ℤ) * ((d * k : ℕ) : ℤ) + ν := by
      have hk1 : x < (k : ℝ) * D1 := (div_lt_iff₀ hD1).mp hkD.1
      have hdk : x < (d : ℝ) * (k : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hfad : (d : ℝ) * (k : ℝ) ≤ (fa : ℝ) * ((d : ℝ) * (k : ℝ)) := by
        have h1 : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
        have h2 : (0 : ℝ) ≤ (d : ℝ) * (k : ℝ) := by positivity
        nlinarith
      have h3 : (0 : ℝ) ≤ (fa : ℝ) * ((d : ℝ) * (k : ℝ)) + (ν : ℝ) := by linarith
      exact_mod_cast h3
    exact pt X ξ γ fa ν x κ D1 D2 a d k hfa hsm hd.1.1 hdD hkD hq
  rw [e1]
  unfold EngineAsm.EngSum
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [bij_step X ξ γ fa ν x κ D1 D2 a hfa hx hD1 hD12 hD2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum]
  rfl

end Cof2T3RectProof

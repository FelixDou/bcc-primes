import R2
import BCCResidue

/-!
# Lower bound for a sifted shift with cofactor congruent to 3 modulo 4

Adapted from Moduli2Tuple.lean, Scott D. Hughes,
chowla-shifted-primes-lean v1.0.0, copyright 2026 Scott D. Hughes.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
This file uses a different sifted sequence, halves the reference mass,
uses a reduced class modulo 4d, and adjusts the constants in the last step.
All estimates are uniform in the complete tuple.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace BCC.Model

open Finset Filter ModuliPlan ModuliAuxSieve Moduli2Tuple

noncomputable def primes3 (x : ℝ) (a : ℕ) : Finset ℕ :=
  Residue.restricted (lo x a) (hi x a)

lemma mem_primes {x : ℝ} {a h : ℕ} (hh : h ∈ primes3 x a) :
    h ∈ primes x a := (Finset.mem_filter.mp hh).1

noncomputable def halfMass (x : ℝ) (a : ℕ) := mass x a / 2

lemma halfMass_nonneg (x : ℝ) (a : ℕ) : 0 ≤ halfMass x a :=
  div_nonneg (mass_nonneg x a) (by norm_num)

noncomputable def sift3 (x : ℝ) (a : ℕ) : Finset ℕ := (primes3 x a).image fun h => (shift a h).toNat
noncomputable def weight3 (x : ℝ) (a n : ℕ) : ℝ :=
  ∑ h ∈ primes3 x a, if (shift a h).toNat = n then Real.log (h : ℝ) else 0
noncomputable def model3 (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ primes3 x a, Moduli.Lw (W B x) (shift a h).toNat
noncomputable def weighted3 (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ primes3 x a, Moduli.Lw (W B x) (shift a h).toNat * Real.log (h : ℝ)

lemma Ad_even_zero3 {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {d : ℕ} (hd : 2 ∣ d) :
    FundLemma.Ad (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) d = 0 := by
  classical
  unfold sift3 weight3
  rw [Ad_image_fiber]
  apply Finset.sum_eq_zero
  intro h hh
  have hm := Finset.mem_filter.mp hh
  have hspos := shift_pos hs.x_pos.le (tuple_bounds a).1 (mem_primes hm.1)
  have hdiv := (dvd_toNat_iff d _ hspos.le).mp hm.2
  exact (shift_not_even hs (mem_primes hm.1) ((Int.natCast_dvd_natCast.mpr hd).trans hdiv)).elim

/-- Pointwise progression remainders, uniformly before the interval and tuple. -/
lemma pointwise_remainders3 (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ B x D : ℝ) (a : Tuples N κ x),
      Geometry N κ B x a → ∀ d ∈ FundLemma.lvl (z B x) D,
      |FundLemma.Ad (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) d -
        halfMass x (tupleProd a) * FundLemma.gm g d| ≤
          (2*C*hi x (tupleProd a)*(Real.log x/2)^(-A2))*(d : ℝ) := by
  obtain ⟨C,hC,herror⟩ := Residue.progression hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro N κ B x D a hs d hd
  have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
  have hqz : ∀ q ∈ d.primeFactors, (q : ℝ) < z B x := (Finset.mem_filter.mp hd).2.2
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hLp : 0 < Real.log x/2 := by linarith [hs.log_large]
  by_cases h2 : 2 ∣ d
  · rw [gm_even hsq.ne_zero h2, Ad_even_zero3 hs h2]
    simp only [mul_zero, sub_self, abs_zero]
    positivity
  · have hcop : Nat.Coprime d (tupleProd a * 1) := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hqa
      have hqf := Nat.mem_primeFactors.mpr ⟨hq,hqd,hsq.ne_zero⟩
      exact small_not_dvd_tuple hs hq (hqz q hqf) (by simpa using hqa)
    have hc2 : Nat.Coprime d 2 := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hq2
      have hqeq := (Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one
      subst q
      exact h2 hqd
    have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
    have hlog2 : Real.log x/2 ≤ Real.log (hi x (tupleProd a)) :=
      hs.log_lower.trans (Real.log_le_log (by linarith [hs.y_two]) hy12)
    have hno : ∀ h ∈ intervalPrimes (lo x (tupleProd a)) (hi x (tupleProd a)), ¬ h ∣ d := by
      intro h hh hhd
      have hhp := prime_above_z hs hh
      have hpf := Nat.mem_primeFactors.mpr ⟨hhp.1,hhd,hsq.ne_zero⟩
      exact not_lt_of_ge hhp.2.1.le (hqz h hpf)
    have he := herror (tupleProd a) d (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero)
      hcop hc2 (lo x (tupleProd a)) (hi x (tupleProd a)) (Real.log x/2)
      hs.y_two hy12 (by linarith [hs.log_large]) hs.log_lower hlog2
      (by intro h hh; simpa [shift] using (shift_pos hs.x_pos.le (tuple_bounds a).1 hh).le) hno
    rw [gm_odd hsq h2, ← div_eq_mul_one_div]
    unfold sift3 weight3 halfMass mass
    simpa only [primes3, primes, shift, mul_one, mul_assoc, mul_left_comm, mul_comm] using he

lemma remainder_bound3 (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ B x D : ℝ) (a : Tuples N κ x),
      Geometry N κ B x a →
      FundLemma.Rem (sift3 x (tupleProd a)) (weight3 x (tupleProd a))
        (halfMass x (tupleProd a)) g (z B x) D ≤
          (2*C*hi x (tupleProd a)*(Real.log x/2)^(-A2))*D^(2 : ℕ) := by
  obtain ⟨C,hC,he⟩ := pointwise_remainders3 hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro N κ B x D a hs
  apply Rem_le_mul_sq
  · have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
    have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
    exact mul_nonneg (mul_nonneg (by positivity) hy2) (Real.rpow_nonneg (by linarith [hs.log_large]) _)
  · exact he N κ B x D a hs


lemma weight_nonneg3 (x : ℝ) (a n : ℕ) : 0 ≤ weight3 x a n := by
  apply fiberWeight_nonneg
  exact fun h hh => interval_log_nonneg _ _ h (mem_primes hh)

lemma weightedModel_eq3 {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) (hW : 0 ≤ W B x) :
    weighted3 B x (tupleProd a) =
      cW B x*FundLemma.S (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) (z B x) := by
  classical
  unfold sift3 weight3
  rw [S_image_fiber, Finset.sum_filter, Finset.mul_sum]
  unfold weighted3
  apply Finset.sum_congr rfl
  intro h hh
  have hn : (shift (tupleProd a) h).toNat ≠ 0 := by
    have ht := shift_pos hs.x_pos.le (tuple_bounds a).1 (mem_primes hh)
    omega
  have he := ModuliSieveCore.rough_iff B x hW _ hn
  have hc : (∏ q ∈ (Icc 1 ⌊W B x⌋₊).filter Nat.Prime,
      (q : ℝ)/((q : ℝ)-1)) = cW B x := by simp [cW, Moduli.Lw]
  rw [Moduli.Lw, hc]
  simp only [he]
  split_ifs <;> simp_all

/-- The lower sieve with a fixed logarithmic level and an error O(y2 L^-3). -/
theorem sieve3 (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hBand : Moduli.BandEst)
    (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      Geometry N κ B x a ∧
      halfMass x (tupleProd a)/2 - E*cW B x*hi x (tupleProd a)*Real.log x^(-3 : ℝ) ≤
        weighted3 B x (tupleProd a) := by
  obtain ⟨Ks,hKs,hdim⟩ := ModuliAux.bandEst_implies_dim hBand
  obtain ⟨C,hC,hRem⟩ := remainder_bound3 hAP (apExponent Ks B) (apExponent_pos hKs B)
  let E : ℝ := 2*C*(2 : ℝ)^(apExponent Ks B+2*sieveS Ks)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_geometry N hκ B, ModuliModelAnalytic1506.eventually_logW B]
    with x hgeo hlogW a
  have hs := hgeo a
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hz : 2 ≤ (z B x : ℝ) := by
    unfold z
    push_cast
    linarith [Nat.lt_floor_add_one (W B x), hlogW.1]
  have hR := hRem N κ B x (sieveD Ks B x) a hs
  have hRb : FundLemma.Rem (sift3 x (tupleProd a)) (weight3 x (tupleProd a))
      (halfMass x (tupleProd a)) g (z B x) (sieveD Ks B x) ≤
        E*hi x (tupleProd a)*Real.log x^(-3 : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left (ap_budget hKs hs.log_large (B := B))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hy2)
    dsimp [E]
    calc
      _ ≤ (2*C*hi x (tupleProd a)*(Real.log x/2)^(-apExponent Ks B))*(sieveD Ks B x)^2 := hR
      _ ≤ 2*C*(2 : ℝ)^(apExponent Ks B+2*sieveS Ks)*hi x (tupleProd a)*Real.log x^(-3 : ℝ) := by
        nlinarith only [hb]
  have hX := halfMass_nonneg x (tupleProd a)
  have hLow := ModuliSieveCore.lower_half hLower hKs hz g
    (fun q hq => g_admissible ((ModuliAux.mem_primesLT_iff _ q).mp hq).1)
    (hdim g g_two (fun q _ hq => g_le hq) (z B x) hz)
    (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) (halfMass x (tupleProd a))
    (fun n _ => weight_nonneg3 x (tupleProd a) n) hX
  have hc := ModuliSieveCore.cW_nonneg B x
  have hV : 1 ≤ cW B x*FundLemma.V g (z B x) := by
    rw [g_eq_density]
    exact ModuliSieveCore.cW_mul_V B x hlogW.1 1 2
  have he := weightedModel_eq3 hs (by linarith [hlogW.1])
  have hf := ModuliSieveCombine.combine (halfMass x (tupleProd a)) (FundLemma.V g (z B x))
    (cW B x) (FundLemma.Rem (sift3 x (tupleProd a)) (weight3 x (tupleProd a))
      (halfMass x (tupleProd a)) g (z B x) (sieveD Ks B x))
    (FundLemma.S (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) (z B x))
    (E*hi x (tupleProd a)*Real.log x^(-3 : ℝ)) hc hX hV hLow hRb
  refine ⟨hs,?_⟩
  rw [he]
  convert hf using 1
  ring



lemma weightedModel_le3 {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) :
    weighted3 B x (tupleProd a) ≤ 2*Real.log x*model3 B x (tupleProd a) := by
  classical
  unfold weighted3 model3
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h hh
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hhu := (mem_intervalPrimes _ _ hy2 h).mp (mem_primes hh)
  have hl : Real.log (h : ℝ) ≤ 2*Real.log x :=
    (Real.log_le_log (by exact_mod_cast hhu.1.pos) hhu.2.2).trans hs.log_upper
  exact (mul_le_mul_of_nonneg_left hl (Lw_nonneg _ _)).trans_eq (mul_comm _ _)

/-- Intermediate (i), on the literal prime interval with the residue restriction. -/
theorem lower3 (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ m X0 : ℝ, 0 < m ∧ ∀ x : ℝ, X0 ≤ x → ∀ a : Tuples N κ x,
      m*(x/(tupleProd a : ℝ))/Real.log x ≤ model3 B x (tupleProd a) := by
  obtain ⟨E,hE,hsieve⟩ := sieve3 hAP hLower hBand N hκ B
  obtain ⟨c,hc,hmass⟩ := eventually_mass_lower hDy N hκ B
  have hsmall := ModuliModelAnalytic1506.eventually_cW_small B hBand hE
    (by positivity : 0 < c/32)
  have hfinal : ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      (c/32)*(x/(tupleProd a : ℝ))/Real.log x ≤ model3 B x (tupleProd a) := by
    filter_upwards [hsieve,hmass,hsmall] with x hx hm he a
    obtain ⟨hs,hsiev⟩ := hx a
    have hL : 0 < Real.log x := by linarith [hs.log_large]
    have hlo : 0 ≤ lo x (tupleProd a) := by linarith [hs.y_two]
    have hyy := lo_hi hs.x_pos.le (tuple_bounds a).1
    have hhi : 0 ≤ hi x (tupleProd a) := hlo.trans hyy.1
    have hcoef : E*cW B x*Real.log x^(-3 : ℝ) ≤ c/32 := by
      have hp : Real.log x^(-3 : ℝ) ≤ Real.log x^(-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs.log_large (by norm_num)
      exact (mul_le_mul_of_nonneg_left hp
        (mul_nonneg hE (ModuliSieveCore.cW_nonneg B x))).trans he
    have herr : E*cW B x*hi x (tupleProd a)*Real.log x^(-3 : ℝ) ≤
        (c/16)*lo x (tupleProd a) := by
      have he1 := mul_le_mul_of_nonneg_right hcoef hhi
      have he2 := mul_le_mul_of_nonneg_left hyy.2.1 (show 0 ≤ c/32 by positivity)
      nlinarith only [he1,he2]
    have hmain : (c/16)*lo x (tupleProd a) ≤ weighted3 B x (tupleProd a) := by
      have hmx := hm a
      unfold halfMass at hsiev
      linarith
    have hwm := weightedModel_le3 hs
    have hlow : ((c/32)*lo x (tupleProd a))/Real.log x ≤ model3 B x (tupleProd a) := by
      apply (div_le_iff₀ hL).mpr
      nlinarith only [hmain,hwm]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hyy.2.2 (show 0 ≤ c/32 by positivity)) hL.le).trans hlow
  obtain ⟨X0,hX0⟩ := eventually_atTop.mp hfinal
  exact ⟨c/32,X0,by positivity,hX0⟩

/-- Normalize the denominator by the product of the tuple and log x. -/
theorem lower_normalized3 (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ m X0 : ℝ, 0 < m ∧ ∀ x : ℝ, X0 ≤ x → ∀ a : Tuples N κ x,
      m*x/((tupleProd a : ℝ)*Real.log x) ≤ model3 B x (tupleProd a) := by
  obtain ⟨m,X0,hm,hbound⟩ := lower3 hAP hLower hDy hBand N hκ B
  refine ⟨m,X0,hm,?_⟩
  intro x hx a
  simpa only [div_mul_eq_div_div, mul_div_assoc] using hbound x hx a


lemma model_eq {x B : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    model3 B x a =
    ∑ h ∈ (Icc 1 (⌊2*x⌋₊+2)).filter (fun h : ℕ =>
      h.Prime ∧ h % 4 = 3 ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x),
      Moduli.Lw (W B x) (shift a h).toNat := by
  apply sum_congr _ fun _ _ => rfl
  change (primes x a).filter (fun h => h % 4 = 3) = _
  rw [primes_eq_bounded hx ha]
  ext h
  simp only [mem_filter]
  tauto

theorem h2 (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) : OMA.R_arxiv_2401_00270_R2.H2 := by
  intro N B
  obtain ⟨m,X0,hm,hbound⟩ := lower_normalized3 hAP hLower hDy hBand N
    (by norm_num : (0:ℝ) < 1) B
  refine ⟨m,hm,?_⟩
  filter_upwards [eventually_ge_atTop X0, eventually_ge_atTop (0:ℝ)] with x hx hx0
  have hw : w N 1 x = fun i : Fin (N+1) => Real.log x ^ (1/10:ℝ) * (16:ℝ)^i.val := by
    funext i
    norm_num [w,k]
  have hv : ∀ a : Tuples N 1 x, m*x/((tupleProd a : ℝ)*Real.log x) ≤
      ∑ h ∈ (Icc 1 (⌊2*x⌋₊+2)).filter (fun h : ℕ =>
        h.Prime ∧ h % 4 = 3 ∧ x < (shift (tupleProd a) h : ℝ) ∧ (shift (tupleProd a) h : ℝ) ≤ 2*x),
        Moduli.Lw (W B x) (shift (tupleProd a) h).toNat := by
    intro a
    exact (hbound x hx a).trans_eq (model_eq hx0 (tuple_bounds a).1)
  unfold Tuples tupleProd at hv
  rw [hw] at hv
  exact hv

end BCC.Model

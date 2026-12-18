import Moduli2Tuple

/-!
# Sifting with cofactor primes restricted to 3 mod 4
This extends the residue argument in S. D. Hughes, ModuliAuxSieve.lean
(2026, v1.0.0, Apache License 2.0) by adding a congruence modulo four.
The main mass is half of the full prime sum, also when d=1.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BCC.Residue
open Finset ModuliAuxSieve

/-- Combining the restriction with any unit class of odd modulus. -/
lemma combine {d r : ℕ} (hc : d.Coprime 2) (hr : r.Coprime d) :
    ∃ b : ℕ, b.Coprime (4*d) ∧ ∀ p : ℕ,
      (p % 4 = 3 ∧ p % d = r % d) ↔ p % (4*d) = b % (4*d) := by
  have hcd : Nat.Coprime 4 d := by
    simpa using (hc.symm.pow_left 2)
  let b := Nat.chineseRemainder hcd 3 r
  have h1 : b.val.Coprime 4 := Nat.coprime_iff_gcd_eq_one.mpr
    (b.property.1.gcd_eq.trans (by decide))
  have h2 : b.val.Coprime d := Nat.coprime_iff_gcd_eq_one.mpr
    (b.property.2.gcd_eq.trans hr.gcd_eq_one)
  refine ⟨b.val, Nat.coprime_mul_iff_right.mpr ⟨h1,h2⟩, ?_⟩
  intro p
  change (p ≡ 3 [MOD 4] ∧ p ≡ r [MOD d]) ↔ p ≡ b.val [MOD 4*d]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcd]
  exact ⟨fun h => ⟨h.1.trans b.property.1.symm,h.2.trans b.property.2.symm⟩,
    fun h => ⟨h.1.trans b.property.1,h.2.trans b.property.2⟩⟩

noncomputable def restricted (y₁ y₂ : ℝ) :=
  (intervalPrimes y₁ y₂).filter fun p => p % 4 = 3

/-- A two-ended estimate, uniform in all geometric and arithmetic parameters.
Its denominator 2φ(d) is produced by the CRT. -/
theorem progression (hAP : Moduli.APIn) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a d : ℕ), 1 ≤ d →
      Nat.Coprime d (a * 1) → Nat.Coprime d 2 →
      ∀ y₁ y₂ w : ℝ, 2 ≤ y₁ → y₁ ≤ y₂ → 0 < w →
        w ≤ Real.log y₁ → w ≤ Real.log y₂ →
        (∀ p ∈ intervalPrimes y₁ y₂, 0 ≤ ((a * p * 1 : ℕ) : ℤ) - 2) →
        (∀ p ∈ intervalPrimes y₁ y₂, ¬ p ∣ d) →
        |FundLemma.Ad
          ((restricted y₁ y₂).image fun p => (((a * p * 1 : ℕ) : ℤ) - 2).toNat)
          (fun n => ∑ p ∈ restricted y₁ y₂,
            if (((a * p * 1 : ℕ) : ℤ) - 2).toNat = n then Real.log (p : ℝ) else 0) d -
          ((∑ p ∈ intervalPrimes y₁ y₂, Real.log (p : ℝ)) / 2) / (d.totient : ℝ)| ≤
            2 * C * (d : ℝ) * y₂ * w ^ (-A) := by
  obtain ⟨C,hC,h⟩ := APIn_two_ended hAP A hA
  refine ⟨4*C,by positivity,?_⟩
  intro a d hd hcop hc y₁ y₂ w hy₁ hy₁₂ hw hw₁ hw₂ hpos hnd
  have hgcd : Int.gcd (d : ℤ) 2 = 1 := by simpa [Int.gcd] using hc.gcd_eq_one
  obtain ⟨r, _, hr, hres⟩ := exists_residue a 1 d 2 hd hcop hgcd
  obtain ⟨b,hb,he⟩ := combine hc hr
  have hcd : Nat.Coprime 4 d := by simpa using hc.symm.pow_left 2
  have hnd' : ∀ p ∈ intervalPrimes y₁ y₂, ¬ p ∣ 4*d := by
    intro p hp hpd
    have hpp := (mem_intervalPrimes _ _ (by linarith : 0 ≤ y₂) p).mp hp
    rcases hpp.1.dvd_mul.mp hpd with h4 | h'
    · have h2 := hpp.1.dvd_of_dvd_pow (show p ∣ 2^2 by simpa using h4)
      have hl : 2 < p := by exact_mod_cast hy₁.trans_lt hpp.2.1
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by decide) h2)
    · exact hnd p hp h'
  have hset :
      (restricted y₁ y₂).filter (fun p => p % d = r % d) =
      (intervalPrimes y₁ y₂).filter (fun p => p % (4*d) = b % (4*d)) := by
    ext p
    simp only [restricted, mem_filter, and_assoc, he]
  have herr := h (4*d) b (by omega) hb y₁ y₂ w hy₁ hy₁₂ hw hw₁ hw₂
  rw [thetaCop_sub_eq_sum _ _ _ (by linarith) hy₁₂ hnd', Nat.totient_mul hcd,
    show Nat.totient 4 = 2 by decide, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_ofNat, div_mul_eq_div_div] at herr
  rw [Ad_shift_eq_residue_sum (restricted y₁ y₂) a 1 d r 2
    (fun p hp => hpos p (mem_filter.mp hp).1) hres, hset]
  exact herr.trans_eq (by ring)

end BCC.Residue


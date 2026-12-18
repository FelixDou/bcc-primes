import CofPins

namespace CofRough954
open Finset

/-- Smooth primes are read directly from the defining product; coprimality excludes them from r. -/
theorem srRough (hPart : CofPins.SRPart) : CofPins.SRRough := by
  intro Z n p hn hp
  have hn0 : n ≠ 0 := by omega
  refine ⟨fun hs => ?_, fun hr => ?_⟩
  · unfold ArcsAL.sPart at hs
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hs
    have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).1 (hp.dvd_of_dvd_pow hpq)
    subst q
    exact (Finset.mem_filter.1 hq).2
  · by_contra h
    have hpZ : (p : ℝ) ≤ Z := le_of_not_gt h
    obtain ⟨hprod, hcop⟩ := hPart Z n
    have hpn : p ∣ n := hprod ▸ dvd_mul_of_dvd_right hr (ArcsAL.sPart Z n)
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
    have hfac : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn0 hpn).ne'
    have hpow : p ∣ p ^ n.factorization p := dvd_pow_self p hfac
    have hs : p ∣ ArcsAL.sPart Z n := by
      exact dvd_trans hpow (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q)
        (Finset.mem_filter.mpr ⟨hmem, hpZ⟩))
    have hd : p ∣ 1 := by
      simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hs hr
    exact hp.not_dvd_one hd

end CofRough954

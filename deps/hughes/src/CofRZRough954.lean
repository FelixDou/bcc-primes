import CofPins

namespace CofRZRough954
open Finset

theorem rzRough (hRough : CofPins.SRRough) : CofPins.RZRough := by
  intro Z n
  unfold ArcsMS.RZ
  rw [if_pos]
  intro p hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [ArcsAL.rPart, Nat.zero_div] at hp
    simp at hp
  exact (hRough Z n p hn (Nat.prime_of_mem_primeFactors hp)).2 (Nat.dvd_of_mem_primeFactors hp)


end CofRZRough954

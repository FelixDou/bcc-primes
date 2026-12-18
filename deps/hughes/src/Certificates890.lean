import Mathlib
namespace Price890

theorem weightCertificate (r q t : Real) (hr : Not (r = 0)) (ht : Not (t = 0)) : r^(-1 : Int)*(q/t)-1/t = (q-r)/(r*t) := by simp only [zpow_neg_one]; field_simp [hr, ht]

theorem primeReciprocalCertificate (p x : Real) (hp : Not (p = 0)) (hp1 : Not (p - 1 = 0)) (hx : Not (x = 0)) : 1 / (x * p) + 1 / (p * (p - 1)) * (1 / x) = 1 / (x * (p - 1)) := by field_simp [hp, hp1, hx] <;> ring

theorem wrongDyadicFactor : (4100 : Real) < 6400 := by norm_num

theorem holderHalfFails : (1/2 : Real) * (1 : Real) ^ (1/3 : Real) * (1 : Real) ^ (2/3 : Real) < 1 := by norm_num

theorem totientSquareNeedsConstant : Nat.totient 2 ^ 2 < 2 := by rw [Nat.totient_prime Nat.prime_two]; norm_num

end Price890

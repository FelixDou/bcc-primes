import RootcountDefs

namespace RootcountCPlan
open scoped BigOperators

noncomputable def ruPairs (u S : ℕ) (c0 v0 d0 : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Ico 0 (u*S : ℤ)) ×ˢ (Finset.Ico 0 (u*S : ℤ))).filter
    (fun q => q ∈ Rootcount.Ru u S c0 v0 d0)

noncomputable def ruExp (u S : ℕ) (c0 v0 d0 h k : ℤ) : ℂ :=
  ∑ q ∈ ruPairs u S c0 v0 d0, Complex.exp (2*(Real.pi : ℂ)*Complex.I*
    (((h : ℝ)*q.1+(k : ℝ)*q.2)/((u*S : ℕ) : ℝ) : ℂ))

noncomputable def ruModPairs (u S : ℕ) (c0 v0 d0 : ℤ) : Finset (ZMod (u*S) × ZMod (u*S)) := by
  classical
  exact (ruPairs u S c0 v0 d0).image (fun q => ((q.1 : ZMod (u*S)),(q.2 : ZMod (u*S))))

def RuPins : Prop :=
  ruPairs 1 1 0 0 0 = {(0,0)} ∧
  ruPairs 2 1 0 0 0 = {(1,1)} ∧
  ruPairs 2 2 1 1 1 = {(1,1),(3,3)} ∧
  ruModPairs 1 1 0 0 0 = {(0,0)} ∧
  (∀ h k : ℤ, ruExp 1 1 0 0 0 h k = 1) ∧
  Int.ModEq 1 ((1 : ℤ)*0-0*0) 1 ∧
  Int.ModEq 2 ((2 : ℤ)*1-1*1) 1 ∧
  Nat.gcd 1 1 = 1 ∧ (1 / Nat.gcd 1 1 : ℕ) = 1 ∧
  Nat.gcd (Int.gcd (1*2+1*2) (1*0*1)) (2*2) = 4 ∧
  (2*Nat.gcd (2 : ℤ).natAbs 2 : ℕ) = 4 ∧
  Nat.gcd (Int.gcd (1*2+1*2) (1*1*1)) (2*2) = 1 ∧
  (1 : ℝ)⁻¹ = 1 ∧ (1 : ℝ)^(13/16 : ℝ) = 1 ∧
  (1 : ℝ)^(1/4 : ℝ) = 1


end RootcountCPlan

import Mathlib
open Matrix
noncomputable def Kl (m : ℕ) [NeZero m] (h k : ℤ) : ℂ := ∑ y : (ZMod m)ˣ, ZMod.stdAddChar ((h : ZMod m) * (y : ZMod m) + (k : ZMod m) * ((y⁻¹ : (ZMod m)ˣ) : ZMod m))
def tau3 (m : ℕ) : ℕ := ∑ d ∈ m.divisors, (m / d).divisors.card
def RootSet (A B : ℝ) (S : ℕ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (I1 I2 I3 : Set ℝ) : Set (ℤ × ℤ × ℤ × ℤ) := {q | 1 ≤ q.1 ∧ 1 ≤ q.2.2.1 ∧ 0 ≤ q.2.1 ∧ q.2.1 < q.1 ∧ q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1 ∧ (q.1 : ℝ) / A ∈ I1 ∧ (q.2.2.1 : ℝ) / B ∈ I2 ∧ (q.2.1 : ℝ) / (q.1 : ℝ) ∈ I3 ∧ (q.1 : ZMod S) = g0 0 0 ∧ (q.2.1 : ZMod S) = g0 0 1 ∧ (q.2.2.1 : ZMod S) = g0 1 0 ∧ (q.2.2.2 : ZMod S) = g0 1 1}
namespace Rootcount
/-- Canonical integer representatives of the residue pairs in line 1139. -/
def Ru (u S : ℕ) (c0 v0 d0 : ℤ) : Set (ℤ × ℤ) :=
  {q | 0 ≤ q.1 ∧ q.1 < (u * S : ℕ) ∧ 0 ≤ q.2 ∧ q.2 < (u * S : ℕ) ∧
    Int.ModEq S q.1 c0 ∧ Int.ModEq S q.2 v0 ∧
    Int.ModEq (u * S) (q.1 * q.2) ((u : ℤ) * d0 - 1)}
noncomputable def primeWeight (u S : ℕ) : ℝ :=
  ∏ p ∈ u.primeFactors.filter (fun p => ¬p ∣ S), (1 - 1 / (p : ℝ))
noncomputable def slFactor (S : ℕ) : ℝ :=
  ∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)
noncomputable def Tm (m : ℕ) : ℕ :=
  Nat.card {q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ //
    (q.1 : ZMod m) + (q.2.1 : ZMod m) = (q.2.2.1 : ZMod m) + (q.2.2.2 : ZMod m) ∧
    ((q.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) =
    ((q.2.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.2.2⁻¹ : (ZMod m)ˣ) : ZMod m)}
noncomputable def progressionSum (A : ℝ) (S : ℕ) (u0 : ZMod S) (I : Set ℝ) : ℝ := by
  classical
  exact ∑ u ∈ (Finset.Icc 1 ⌊16 * A⌋₊).filter
    (fun (u : ℕ) => (u : ZMod S) = u0 ∧ (u : ℝ) / A ∈ I), primeWeight u S
/-- A nontrivial residue class used by the S=2 RootSet pin. -/
def sampleG2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  ⟨!![0, 1; 1, 0], by decide⟩
def BindingPins : Prop :=
  (∀ h k : ℤ, Kl 1 h k = 1) ∧
  (∀ (m : ℕ) [NeZero m], Kl m 0 0 = (Nat.totient m : ℂ)) ∧
  Kl 3 1 1 = -1 ∧
  tau3 1 = 1 ∧ tau3 2 = 3 ∧ tau3 12 = 18 ∧
  (∀ (A B : ℝ) (S : ℕ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
    (I1 I2 I3 : Set ℝ) (q r : ℤ × ℤ × ℤ × ℤ),
    q ∈ RootSet A B S g0 I1 I2 I3 → r ∈ RootSet A B S g0 I1 I2 I3 →
    q.1 = r.1 → q.2.2.1 = r.2.2.1 → q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∧
  RootSet 2 2 1 1 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} ∧
  RootSet 2 2 2 sampleG2 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} ∧
  riemannZeta 2 = (Real.pi : ℂ)^2 / 6 ∧
  Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
  Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24

def EdgePins : Prop :=
  Ru 1 1 0 0 0 = {(0,0)} ∧ Ru 2 1 0 0 0 = {(1,1)} ∧
  Ru 2 2 1 1 1 = {(1,1),(3,3)} ∧
  primeWeight 1 1 = 1 ∧ primeWeight 2 1 = 1/2 ∧ primeWeight 2 2 = 1 ∧
  slFactor 1 = 1 ∧ slFactor 2 = 3/4 ∧ slFactor 3 = 8/9 ∧
  Tm 1 = 1 ∧ Tm 2 = 1 ∧ Tm 3 = 6 ∧
  Int.gcd 0 0 = 0 ∧ (∀ m : ℕ, Nat.gcd (Int.gcd 0 0) m = m) ∧
  (∀ m : ℕ, 1 ≤ m → m / Nat.gcd (Int.gcd 0 0) m = 1) ∧
  Nat.card (Set.univ : Set ℤ) = 0 ∧
  (0 : ℝ) / 0 = 0 ∧ (0 : ℝ)⁻¹ = 0 ∧
  (0 : ℝ) ^ (-(1/100 : ℝ)) = 0 ∧ (1 : ℝ) ^ (-(1/100 : ℝ)) = 1
end Rootcount

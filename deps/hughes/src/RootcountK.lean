import RootcountDefs
namespace Rootcount
def K : Prop := ∀ (m : ℕ) [NeZero m], 1 ≤ m → ∀ h k : ℤ,
  ‖Kl m h k‖ ^ 4 * (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ) ≤
    2 * (m : ℝ) ^ 4 * tau3 m
def Orthogonality : Prop := ∀ (m : ℕ) [NeZero m], 1 ≤ m →
  (∑ h : ZMod m, ∑ k : ZMod m, ‖Kl m (h.val : ℤ) (k.val : ℤ)‖ ^ 4) =
    (m : ℝ) ^ 2 * (Tm m : ℝ)
def UnitInvariance : Prop := ∀ (m : ℕ) [NeZero m], 1 ≤ m →
  ∀ (h k : ℤ) (s : (ZMod m)ˣ),
    Kl m (h * ((s : ZMod m).val : ℤ)) (k * (((s⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℤ)) = Kl m h k
def TmBound : Prop := ∀ m : ℕ, 1 ≤ m → Tm m ≤ 2 * m ^ 2 * tau3 m
/-- m=4, h=k=1 gives Kl=-2, both sides 32 and 3072. -/
def KNonvacuous : Prop :=
  ¬ Nat.Prime 4 ∧ (1 : ZMod 4) * 1 ≠ 0 ∧ Kl 4 1 1 = -2 ∧
  ‖Kl 4 1 1‖ ^ 4 * (Nat.totient (4 / Nat.gcd (Int.gcd 1 1) 4) : ℝ) = 32 ∧
  2 * (4 : ℝ) ^ 4 * tau3 4 = 3072 ∧ (32 : ℝ) ≤ 3072
end Rootcount

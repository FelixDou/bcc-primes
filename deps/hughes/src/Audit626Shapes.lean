import HeadPlan602

/-! Sharpened statements found in the unit audit. Statements only.
No inherited definition is repeated. PairCount drops only Y>=0.
DiscT0Bound drops only unimodularity, retaining every other frozen binder.
-/
namespace Audit626Shapes
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

open Classical in
def StrongPairCount : Prop :=
  ∀ (X : Data) (Y : ℝ),
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) ≤ 16 * Y ^ 2 ∧
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) ≤
      16 * Y ^ 2 * ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
        (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j)

 def DiscT0Bound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
            ∑ a : Tup X, ∑ b : Tup X,
              if Nat.Coprime (aval a) (aval b) then
                sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
                  (Dfull k (Real.log x) A0 ν α β M N (aval a) (aval b) -
                    Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b))
              else 0‖ ≤
          C * (M * N) * (Sa * Sb) ^ 2 * Real.log x ^ (3 * A0 + 3)

end Audit626Shapes

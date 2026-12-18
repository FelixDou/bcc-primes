import HeadDefs

/-!
Required HBody non-vacuity, the paper lines 1029-1037 (bands/cutoffs: line 640).
Only definitions and a closed statement. No conclusion of H, Split or another
stage is a hypothesis. Audit this statement before proving it.
-/

namespace EngineHead

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- The fixed smooth cutoff, centered at zero with radii four and five. -/
noncomputable def nonvacHPsi : ℝ → ℝ :=
  (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

/-- A smooth cutoff positive precisely on the interval (1,4). -/
noncomputable def nonvacHEta : ℝ → ℝ :=
  (⟨1, 3 / 2, by norm_num, by norm_num⟩ : ContDiffBump (5 / 2 : ℝ))

/-- Every fixed and varying hypothesis of HBody is jointly attained for
arbitrarily large real x, with all three coefficient functions nonzero on
their relevant supports and an actual coprime raw summand present. -/
def NonvacH : Prop :=
  ∃ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    (ν = 1 ∧ K0 = 21 ∧ c = 2 ∧ κ = 1 / 10 ∧ θ = 3 / 10 ∧
      A0 = 2 ∧ E0 = 1 / 20 ∧ Cflat = 600 ∧ cY = 1 ∧ cθ = 1 ∧
      ηm = 1 ∧ ψm = 1 ∧ T0 = 5 ∧ v0 = 1 / 32 ∧ ψ = nonvacHPsi) ∧
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
    (∀ x, |ψ x| ≤ ψm) ∧ (∀ x, T0 < |x| → ψ x = 0) ∧
    (∀ x, |x| ≤ 4 → ψ x = 1) ∧
    ν ≠ 0 ∧ 2 ≤ c ∧ 0 < κ ∧ 0 < θ ∧ 2 * θ + 3 * κ < 1 ∧ 0 < E0 ∧
    E0 + 1 < A0 ∧ 2 * E0 + 2 ≤ κ * K0 ∧
    20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat ∧
    0 < cY ∧ 0 < cθ ∧ 0 < v0 ∧
    (ψ 0 = 1 ∧ ψ 4 = 1 ∧ ψ 5 = 0) ∧
    ∀ xstar : ℝ, ∃ x : ℝ, xstar ≤ x ∧ 2 ≤ x ∧
      ∃ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ)
        (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k ∧
        X.J = ⌊Real.log x ^ κ⌋₊ ∧
        (∀ i : Fin X.K, v0 ≤ Vb X i) ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ x ^ (2 : ℝ) ∧
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) ∧
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
        (∀ m : ℤ, ‖α m‖ ≤ Sa) ∧
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) →
            ¬ (p : ℤ) ∣ s) ∧
        (∀ s : ℤ, ‖β s‖ ≤ Sb) ∧
        Sa = 1 ∧ Sb = 1 ∧ (∀ p : ℕ, ξ p = 1) ∧
        (∃ m : ℤ, α m = 1) ∧ (∃ s : ℤ, β s = 1) ∧
        (∀ i : Fin X.K, ∃ p : ℕ, p ∈ P X i ∧ ξ p = 1) ∧
        k.η = nonvacHEta ∧ ContDiff ℝ (⊤ : ℕ∞) k.η ∧
        (k.η 1 = 0 ∧ k.η 2 = 1 ∧ k.η 4 = 0) ∧
        (∃ y : ℕ, k.Y = 2 ^ y) ∧
        ∃ a b : Tup X,
          Nat.Coprime (aval a) (aval b) ∧
          0 < k.η ((aval a : ℝ) / k.Y) ∧ 0 < k.η ((aval b : ℝ) / k.Y) ∧
          ∃ m kk r s : ℤ,
            m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋ ∧ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋ ∧
            r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋ ∧ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋ ∧
            α m = 1 ∧ α r = 1 ∧ β kk = 1 ∧ β s = 1 ∧
            rawQ ν (aval a) (aval b) m kk r s

end EngineHead

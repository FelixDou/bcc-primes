import RootDefs

namespace EngineRoot
open Reg Count Dirty Engine

def A : Prop :=
  ∀ (K0 : ℕ) (κ θ A0 E0 Cflat Cmain : ℝ), 1 ≤ K0 → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (J R : ℕ) (f : ℝ), J = ⌊L ^ κ⌋₊ → R = ⌈L ^ (θ + 2 * κ)⌉₊ →
      L ^ Cflat ≤ f →
      1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ 1 ∧
      L ^ (4 * (1 : ℝ) * K0 + 1) ≤ f ∧
      Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
        L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) ≤ L ^ (-E0) ∧
      Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0))

end EngineRoot

import EndDefs

/-!
# Frozen definitions for Headline (the paper lines 881-902, 947, 1029-1037)

Imports the frozen `EndDefs` by name. Only definitions; no proofs.

Here `M`, `N` are the paper's `M`, `N'`, and `ξ : ℕ → ℂ` is given on primes; `ξ(a) = sig ξ a` (line 883,
`ξ` multiplicative on `A_T`).

* `rawQ ν a b m kk r s` : the condition `(mk+ν)/a = (rs+ν)/b ∈ ℕ` of line 883, as
 `∃ h > 0, mk + ν = ah ∧ rs + ν = bh`.
* `QXi` : `Q_Y^ξ` of line 883, with the sums over `1 ≤ m, r ≤ 2M`, `1 ≤ k, s ≤ 2N`.
* `QMaj` : `Q_Y^{ξ,maj}` of line 892, over all `a, b`, with `H_ν(bmk - ars; a, b)`.
* `Dfull` : the paper's `𝒟(a,b)` of line 894 (no primitivity restriction; `EngineEnd.Dprim` has it).
* `copSum τ` : `∏ V_i^{-2} ∑_{(a,b)=1} τ(a) conj τ(b) 𝒟(a,b)` (line 898), for `τ = ξ` or `τ = σ`.
* `gcdSum` : the terms of `Q_Y^ξ - Q_Y^{ξ,maj}` with `(a,b) > 1`.
* `OBodyIn`, `WIn` : the exact texts of the audited `EngineEnd.OBody` and `EngineEnd.W`.
-/

namespace EngineHead

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- `(mk+ν)/a = (rs+ν)/b ∈ ℕ` (line 883). -/
def rawQ (ν : ℤ) (a b : ℕ) (m kk r s : ℤ) : Prop :=
  ∃ h : ℤ, 0 < h ∧ m * kk + ν = a * h ∧ r * s + ν = b * h

open Classical in
/-- `Q_Y^ξ` (line 883). -/
noncomputable def QXi (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if rawQ ν (aval a) (aval b) m kk r s then
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0

/-- `Q_Y^{ξ,maj}` (line 892), over all `a, b`. -/
noncomputable def QMaj (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
              Hnu k L A0 ν ((aval b : ℤ) * m * kk - (aval a : ℤ) * r * s) (aval a) (aval b)

/-- The paper's `𝒟(a,b)` (line 894), all `m, k, r, s`. -/
noncomputable def Dfull (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N : ℝ) (a b : ℕ) : ℂ :=
  ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        Dterm k L A0 ν α β a b m kk r s

/-- `∏ V_i^{-2} ∑_{(a,b)=1} τ(a) conj τ(b) 𝒟(a,b)` (line 898). -/
noncomputable def copSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (τ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      if Nat.Coprime (aval a) (aval b) then
        sig τ (aval a) * (starRingEnd ℂ) (sig τ (aval b)) * Dfull k L A0 ν α β M N (aval a) (aval b)
      else 0

open Classical in
/-- The terms of `Q_Y^ξ - Q_Y^{ξ,maj}` with `(a,b) > 1`. -/
noncomputable def gcdSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      if Nat.Coprime (aval a) (aval b) then 0 else
        sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
          ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                ((if rawQ ν (aval a) (aval b) m kk r s then 1 else 0) -
                  Hnu k L A0 ν ((aval b : ℤ) * m * kk - (aval a : ℤ) * r * s) (aval a) (aval b))

/-- The exact text of the audited `EngineEnd.W`. -/
def WIn : Prop :=
  ∀ (X : Data) (a b : Tup X),
    0 ≤ wAB X a b ∧ wAB X a b ≤ 1 ∧
    1 - wAB X a b ≤ ∑ i : Fin X.K,
      ((X.J : ℝ) * (1 / ((a i).1 * Vb X i) + 1 / ((b i).1 * Vb X i)) +
        (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2)

/-- The exact text of the audited `EngineEnd.OBody`. -/
def OBodyIn : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        0 < M → x ^ (1 / 6 : ℝ) ≤ k.Y * M → x ^ (1 / 6 : ℝ) ≤ N → 2 ^ n * k.Y * M ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ = 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) →
        ‖pairSum X k (Real.log x) A0 ν M N σ α β‖ ≤
          Ch * (n : ℝ) * (k.Y * M * N) * (Sa * Sb) ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

/-- The closed statements of Endpoint that the targets may use. The top-level audit discharges them with the
audited proofs (`AuditEndpoint.obody`, `AuditEndpoint.w`). -/
def Inputs : Prop := OBodyIn ∧ WIn

end EngineHead

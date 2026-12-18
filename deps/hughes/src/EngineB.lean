import EngineDefs

/-!
Frozen target B, its non-vacuity instance, and edge controls.
Definitions only. Imports the recorded EngineDefs module (n16), byte for byte.
No target proof is included; the other family audits before proof work.
-/

namespace Engine

/-- f = exp(w_1), with zero-based Fin and the equality used only for typing. -/
noncomputable def BFirst (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Dirty.Data)
    (hX : X.K = K0) : ℝ :=
  Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)))

/-- The exact band, spacing, start and scale hypotheses consumed by B. -/
def BHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : Dirty.Data) (hX : X.K = K0) (k : Dirty.Kern) : Prop :=
  (∀ i : Fin X.K,
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) ∧
  (X.J : ℝ) ≤ L ^ κ ∧
  1 ≤ k.Y ∧ BFirst K0 hK0 X hX ≤ cY * k.Y

/-- Edge values are conclusions, not assumptions excluding the edges. -/
def BZeroPins : Prop :=
  (0 : ℝ)⁻¹ = 0 ∧
  (0 : ℝ) ^ (-(1 / 3 : ℝ)) = 0 ∧
  Real.exp 0 ^ (-(1 / 3 : ℝ)) = 1 ∧
  (0 : ℝ) ^ (1 : ℝ) = 0 ∧
  (⌊Real.exp (0 : ℝ)⌋₊ : ℕ) = 1 ∧
  (⌊(0 : ℝ) ^ (1 : ℝ)⌋₊ : ℕ) = 0 ∧
  ENNReal.ofReal (-1 : ℝ) = 0 ∧
  (∀ C : ℝ, ENNReal.ofReal (C * (0 : ℝ) ^ (-(1 / 3 : ℝ))) = 0) ∧
  (∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Dirty.Data) (hX : X.K = K0),
    0 < BFirst K0 hK0 X hX ∧
    (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) = 0 →
      BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) = 1))

/-- Uniform bad-measure target. The constants precede all varying data. -/
def B : Prop :=
  BZeroPins ∧
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∃ Cbad L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      ∀ (X : Dirty.Data) (hX : X.K = K0) (k : Dirty.Kern)
        (G : Finset (Dirty.Site X)),
        Reg.IsG (Dirty.setup X) G → BHyp K0 hK0 c κ Cflat cY L X hX k →
        MeasureTheory.volume
          {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)} ≤
          ENNReal.ofReal (Cbad * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)))

/-- An omission in the scale window forces failure at zero, using Y>=1. -/
def BZeroControl : Prop :=
  ∀ (X : Dirty.Data) (k : Dirty.Kern) (G : Finset (Dirty.Site X)),
    1 ≤ k.Y →
    (∃ Dd : ℕ, Dirty.IsOmission X G Dd ∧ k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0) →
    ¬ Test1r X k G 0

/-- Arbitrarily large admissible data at the full floor scale, with a bad point. -/
def BNonVac : Prop :=
  BZeroControl ∧
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∀ Lstar : ℝ, ∃ (L : ℝ) (X : Dirty.Data) (hX : X.K = K0)
      (k : Dirty.Kern) (G : Finset (Dirty.Site X)),
      Lstar ≤ L ∧ X.J = ⌊L ^ κ⌋₊ ∧
      Reg.IsG (Dirty.setup X) G ∧ BHyp K0 hK0 c κ Cflat cY L X hX k ∧
      (∃ Dd : ℕ, Dirty.IsOmission X G Dd ∧ k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0) ∧
      ¬ Test1r X k G 0

end Engine

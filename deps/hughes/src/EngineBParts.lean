import EngineB

/-!
Helper statements for target B. Definitions and closed Props only.
All recorded definitions are imported unchanged. Proofs require a separate audit.
-/

namespace EngineBParts

open scoped BigOperators
open MeasureTheory Count Dirty Engine

/-- Actual omission choices, mapped to their natural products. -/
noncomputable def omissions (X : Data) (G : Finset (Site X)) : Finset ℕ := by
  classical
  exact (Fintype.piFinset (fun i : Fin X.K => G.filter (fun q => q.1 = i))).image
    (fun o => ∏ q ∈ G \ Finset.univ.image o, val (X := X) q)

/-- Distinct natural products DZ, without assuming that their representations are unique. -/
noncomputable def products (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) : Finset ℕ := by
  classical
  exact ((omissions X G).product (ZTuples X I m)).image
    (fun dy => dy.1 * ∏ i, dy.2 i)

/-- Saturated closed-sublevel bound; negative radii are included via ofReal. -/
def OneFrequency : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ δ : ℝ,
    (volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ} ≤
      ENNReal.ofReal (min 1 (2 * δ))) ∧
    (1 / 2 ≤ δ → volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ} = 1)

/-- Exact omission interface, positivity, counting, and the empty-list pin. -/
def OmissionCount : Prop :=
  (∀ (X : Data) (G : Finset (Site X)),
    (∀ d : ℕ, d ∈ omissions X G ↔ IsOmission X G d) ∧
    (∀ d ∈ omissions X G, 0 < d) ∧
    (Reg.IsG (setup X) G → (omissions X G).card ≤ (X.J + 1) ^ X.K)) ∧
  (∀ X : Data, omissions X ∅ = if X.K = 0 then {1} else ∅)

/-- Normalization, with zero-band factors left at zero rather than inverted away. -/
def TupleWeights : Prop :=
  (∀ (X : Data) (i : Fin X.K),
    0 ≤ Vb X i ∧
    (∑ p ∈ P X i, ((p : ℝ) * Vb X i)⁻¹) = if Vb X i = 0 then 0 else 1) ∧
  (∀ (X : Data) (I : Finset (Fin X.K)),
    (∀ x ∈ TfTuples X I, 0 < ∏ i, x i) ∧
    (∀ x ∈ TfTuples X I,
      0 ≤ ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) ∧
    (∑ x ∈ TfTuples X I,
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
        (if Vb X i = 0 then (0 : ℝ) else 1) ∧
    (∑ x ∈ TfTuples X I,
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) ≤ 1)

/-- The first-test union bound needs IsG and Y>=1, but no band formula. -/
def Test1Bound : Prop :=
  ∀ (X : Data) (k : Kern) (G : Finset (Site X)),
    Reg.IsG (setup X) G → 1 ≤ k.Y →
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} ≤
      ENNReal.ofReal (2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (-(1 / 2 : ℝ)))

/-- DZ pins and a deliberately loose 1/5 count exponent (1/6 is sufficient). -/
def ProductCount : Prop :=
  (∀ (X : Data) (G : Finset (Site X)) (m : Fin X.K),
    products X G ∅ m = omissions X G) ∧
  (∀ (X : Data) (G : Finset (Site X)) (I : Finset (Fin X.K)) (m : Fin X.K) (a : ℕ),
    a ∈ products X G I m ↔
      ∃ d : ℕ, IsOmission X G d ∧
        ∃ y ∈ ZTuples X I m, a = d * ∏ i, y i) ∧
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    Real.exp (30 * (K0 : ℝ)) ≤ L →
    ∀ (X : Data) (hX : X.K = K0) (k : Kern) (G : Finset (Site X)),
      Reg.IsG (setup X) G → BHyp K0 hK0 c κ Cflat cY L X hX k →
      0 ≤ Real.log (BFirst K0 hK0 X hX) ∧
      (∀ i : Fin X.K, Real.log (BFirst K0 hK0 X hX) ≤ X.w i) ∧
      ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
        ((products X G I (I.max' hI)).card : ℝ) ≤ Real.exp (X.w (I.max' hI) / 5)

/-- Markov plus the finite union over I. M uniformly bounds each local envelope. -/
def Test2Markov : Prop :=
  ∀ (X : Data) (G : Finset (Site X)) (M : ℝ), 0 ≤ M →
    (∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
      200 * ((products X G I (I.max' hI)).card : ℝ) ^ 2 *
        Real.exp (-3 * X.w (I.max' hI) / 4) ≤ M) →
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} ≤
      ENNReal.ofReal ((2 : ℝ) ^ X.K * M)

/-- Pure scalar arithmetic, with constants fixed before every varying parameter. -/
def Arithmetic : Prop :=
  (∀ w0 w N : ℝ, 0 ≤ N → w0 ≤ w → N ≤ Real.exp (w / 5) →
    200 * N ^ 2 * Real.exp (-3 * w / 4) ≤ 200 * Real.exp (-(7 / 20 : ℝ) * w0)) ∧
  ∀ (K0 : ℕ), 1 ≤ K0 → ∀ κ Cflat cY : ℝ,
    0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∃ Cbad L0 : ℝ, 0 ≤ Cbad ∧ Real.exp (30 * (K0 : ℝ)) ≤ L0 ∧
      ∀ L : ℝ, L0 ≤ L → ∀ (J : ℕ) (w0 Y : ℝ),
        Cflat * Real.log L ≤ w0 → (J : ℝ) ≤ L ^ κ →
        1 ≤ Y → Real.exp w0 ≤ cY * Y →
        2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ)) +
          200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0) ≤
          Cbad * (Real.exp w0) ^ (-(1 / 3 : ℝ))

end EngineBParts

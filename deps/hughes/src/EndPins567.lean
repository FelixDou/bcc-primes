import EndDefs

/-!
Statements only, for audit before proof. Paper: lines 889-902, 934-947, 1029-1035.
The fixtures are conclusions of existential statements, not assumed validity.
No closed-stage proof is imported and no operator-bound axiom is introduced.
-/

namespace EngineEndPins567

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- All fields of the small Data fixtures, including the unused position data. -/
def Fixture (X : Data) (J : ℕ) (band : Finset ℕ) : Prop :=
  X.K = 1 ∧ X.J = J ∧ (∀ i, X.band i = band) ∧ (∀ i, X.w i = 0) ∧
  X.ρ = 0 ∧ X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0, 1))

noncomputable def eta (u : ℝ) : ℝ := if 1 ≤ u ∧ u ≤ 4 then 1 else 0
noncomputable def kernel : Kern := ⟨2, 1, eta, fun _ => 1, fun _ => 0⟩
noncomputable def sigma (p : ℕ) : ℂ := if p = 3 then Complex.I else 1
noncomputable def alpha (m : ℤ) : ℂ := if m = 1 then 1 + Complex.I else 0
noncomputable def beta (s : ℤ) : ℂ :=
  if s = 2 then 1 else if s = 4 then Complex.I else 0

/-- Every premise of the top-level audit's Bij, specialized to this fixture, as conclusions. -/
def RawValid (X : Data) : Prop :=
  (1 : ℤ) ≠ 0 ∧ 0 < kernel.Y ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
  (∀ q q' : Site X, val q = val q' → q = q') ∧
  (∀ u : ℝ, kernel.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) ∧
  (∀ u : ℝ, |u| ≤ 4 → kernel.ψ1 u = 1) ∧
  (∀ p : ℕ, ‖sigma p‖ = 1) ∧
  (∀ m : ℤ, alpha m ≠ 0 → (1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * 1) ∧
  (∀ s : ℤ, beta s ≠ 0 → (2 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * 2 ∧
    ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) ∧
  (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ,
    IsOmission X G Dd → Dd < 2 ^ (1 : ℕ))

def At (X : Data) (x : AState X 2 2) (P : Vec) (primes : Finset ℕ) : Prop :=
  posA x = P ∧ (grpA x).image (fun q => val q) = primes

/-- Four nonzero endpoint values; two directed raw entries contribute to the sum. -/
def RawPin : Prop :=
  ∃ X : Data, Fixture X 0 {3, 5} ∧ RawValid X ∧
    M1 ((1 : ℝ) / 2) 1 2 = ∅ ∧
    (∀ i : Fin X.K, Vb X i = (8 : ℝ) / 15) ∧
    (∃ x32 x34 x52 x54 : AState X 2 2,
      At X x32 (3, 2) {3} ∧ At X x34 (3, 4) {3} ∧
      At X x52 (5, 2) {5} ∧ At X x54 (5, 4) {5} ∧
      fSig X 2 2 sigma alpha beta x32 = 1 - Complex.I ∧
      fSig X 2 2 sigma alpha beta x34 = -1 - Complex.I ∧
      fSig X 2 2 sigma alpha beta x52 = 1 + Complex.I ∧
      fSig X 2 2 sigma alpha beta x54 = 1 - Complex.I) ∧
    (∃ a b : Tup X, (∀ i, (a i).1 = 3) ∧ (∀ i, (b i).1 = 5) ∧
      wAB X a b = 1) ∧
    opSum X kernel ((1 : ℝ) / 2) 1 1 1 2 sigma alpha beta 1 = (225 : ℂ) / 16 ∧
    pairSum X kernel ((1 : ℝ) / 2) 1 1 1 2 sigma alpha beta = (225 : ℂ) / 16

/-- J=1, one band {3,5,7}: both distinct omissions and repeated omissions. -/
def WeightPin : Prop :=
  ∃ X : Data, Fixture X 1 {3, 5, 7} ∧
    (∀ i : Fin X.K, Vb X i = (71 : ℝ) / 105) ∧
    ∃ a b : Tup X, (∀ i, (a i).1 = 3) ∧ (∀ i, (b i).1 = 5) ∧
      wAB X a b = (15 : ℝ) / 71 ∧ wAB X a a = (36 : ℝ) / 71

/-- Displayed operator-bound type, copied verbatim from EndDefs (top-level audit comparison is external). -/
def KBoundDisplayed : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

/-- Intended eventual proof is rfl. This asserts a definitional display, not KBound. -/
def KBoundPin : Prop := EngineEnd.KBound = KBoundDisplayed

def Pins : Prop := RawPin ∧ WeightPin ∧ KBoundPin

end EngineEndPins567

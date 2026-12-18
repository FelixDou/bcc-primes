import MajFoldDefs
import Bridge
import HeadHnu632
import FoldNVBMain811
import Fold812Pins

/-!
Consistency probe: the folded definitions of `MajFoldDefs` equal the originals by `rfl`; the target
in the original names; the measure input is the closed lemma of Headline; and a fit check of `MajBody`
against the data of the audited `NonVacB`.
-/

namespace MajProbe

theorem m1nu : @ArcsFold.Engine.M1nu = @Engine.M1nu := rfl
theorem cmpnu : @ArcsFold.Engine.cmpNu = @Engine.cmpNu := rfl
theorem hnu : @ArcsFold.EngineEnd.Hnu = @EngineEnd.Hnu := rfl
theorem qmaj : @ArcsFold.EngineHead.QMaj = @EngineHead.QMaj := rfl

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL ArcsMV Complex in
/-- `MajBody` written over the original frozen names (the draft compiled on 2026-11-15). -/
def MajBodyOrig : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E → 0 < cY → 0 < cθ →
    0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 → ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E)

theorem majBody : ArcsFold.ArcsMJ.MajBody = MajBodyOrig := rfl

/-- The measure input is the lemma proved in Headline. -/
theorem arcMeas : ArcsFold.ArcsMJ.ArcMeas :=
  fun L A0 Y ν hν hL hY => HeadHnu632.measure_M1nu_bound L A0 Y ν hν hL hY

open ArcsFold.Dirty ArcsFold.ArcsAL ArcsFold.ArcsMJ ArcsFold.EngineHead in
/-- Fit check: `MajBody` applies, at the `C_♭` it requires and with `Ch`, `x0` fixed first, to the data of
`NonVacB` (headline parameters, `ξ = 1`), with `α` and `β` not identically zero. -/
theorem live (h : ArcsFold.ArcsMJ.MajBody) (C E cX : ℝ) (hC : 0 ≤ C) (hE : 0 < E) (hcX : 0 < cX) (ν : ℤ)
    (hν : ν ≠ 0) :
    ∃ (Ch x : ℝ) (X : Data) (k : Kern) (M N : ℝ) (α β : ℤ → ℂ),
      (∃ m, α m ≠ 0) ∧ (∃ s, β s ≠ 0) ∧
      ‖QMaj X k (Real.log x) 2 ν M N (fun _ => 1) α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E) := by
  have hEta := Fold812Pins.pins.2.2.2.2.2.2.1
  have hPsi := Fold812Pins.pins.2.2.2.2.2.2.2.2.1
  obtain ⟨Cflat0, h1⟩ := h 21 (by norm_num) 2 (1 / 10) (3 / 10) 2 C E 1 1 1 cX (1 / 32) etaNV psiNV
    hEta.2.2.2.1 hEta.2.2.2.2.1 hPsi.2.2.2.1 hPsi.2.2.2.2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hC hE (by norm_num) (by norm_num) hcX (by norm_num)
  obtain ⟨Ch, x0, h2⟩ := h1 (max Cflat0 1) (le_max_left _ _) ν hν
  obtain ⟨x, hx, X, hX, k, M, N, μ, q, s0, χm, χk, ρ, α, β, hRoot, hη, -, hV, -, -, -, -, -, hM, hN,
      hMN, -, -, -, hA, hβs, hβ, hpos⟩ :=
    NVBFold811.nonVacB 1 1 1 C cX (max Cflat0 1) (by norm_num) (by norm_num) (by norm_num) hC hcX
      (le_max_right _ _) x0
  refine ⟨Ch, x, X, k, M, N, α, β, ?_, ?_,
    h2 x hx X hX k M N (fun _ => 1) α β hRoot hη hV hM hN hMN (fun _ => by simp) hA hβs hβ⟩
  · by_contra hα
    push Not at hα
    have : ∀ t, Mal M q s0 χm α t = 0 := fun t => by simp [Mal, ArcsFold.ArcsMV.dpoly, hα]
    simp [this] at hpos
  · by_contra hβ0
    push Not at hβ0
    have : ∀ t, Nbe N q χk β t = 0 := fun t => by simp [Nbe, ArcsFold.ArcsMV.dpoly, hβ0]
    simp [this] at hpos

end MajProbe

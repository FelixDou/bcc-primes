import EngAsmDefs
import CheckMJ
import VsumDefs

/-!
Consistency checks of the target of Engine.

1. `majBodyIn_eq`: the input `MajBodyIn` is, by `rfl`, the statement the audit of MajArcs proved over
 the original names; `majBodyIn` is that statement from the four named inputs.
2. `vin_of`: the input `VIn` follows from the two band estimates of Mertens (V1 and V3) in their
 frozen forms. (The audited proofs of V1 and V3 are composed with it at the outside audit.)
3. `root_fit`: the band hypotheses of `EngineBody` are exactly what `RootHyp` (the standing hypothesis of
 `HBody` and of `MajBodyIn`) asks of the bands, once `J = ⌊L^κ⌋` and a kernel at scale `Y` are put in.
 `EngSum`, `QXi` and `QMaj` do not see `J` (`rfl`).
-/

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL

namespace EngAsmCheck

theorem majBodyIn_eq : EngineAsm.MajBodyIn = MajProbe.MajBodyOrig := rfl

theorem majBodyIn (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) : EngineAsm.MajBodyIn :=
  CheckMJ.majBodyOrig_inputs hF hk hf hs

/-- `VIn` from the frozen forms of V1 (lower bound) and V3 (two-sided, `V = log c + o(1)`). -/
theorem vin_of
    (h1 : ∀ c : ℝ, 2 ≤ c → ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum c w)
    (h3 : ∀ c : ℝ, 1 < c → ∀ eps : ℝ, 0 < eps → ∃ W0 : ℝ, ∀ w : ℝ, W0 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ eps) : EngineAsm.VIn := by
  intro c hc
  obtain ⟨v0, W0, hv0, hV⟩ := h1 c hc
  obtain ⟨W1, hV3⟩ := h3 c (by linarith) 1 one_pos
  refine ⟨v0, Real.log c + 1, max W0 W1, hv0, fun X i hband hw => ?_⟩
  have hVb : Vb X i = Band.Vsum c (X.w i) := by
    show ∑ p ∈ (X.band i).filter Nat.Prime, (1 : ℝ) / p = _
    rw [hband, Band.Vsum]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    tauto
  rw [hVb]
  refine ⟨hV _ (le_trans (le_max_left _ _) hw), ?_⟩
  have := (abs_le.mp (hV3 _ (le_trans (le_max_right _ _) hw))).2
  linarith

example (X : Data) (j : ℕ) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    QXi { X with J := j } k ν M N ξ α β = QXi X k ν M N ξ α β := rfl

example (X : Data) (j : ℕ) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    QMaj { X with J := j } k L A0 ν M N ξ α β = QMaj X k L A0 ν M N ξ α β := rfl

example (X : Data) (j : ℕ) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    EngineAsm.EngSum { X with J := j } ν M N γ ξ α β = EngineAsm.EngSum X ν M N γ ξ α β := rfl

/-- The band hypotheses of `EngineBody`, with `J = ⌊L^κ⌋` and a kernel at scale `Y`, give `RootHyp`. -/
theorem root_fit (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm x Y : ℝ) (η0 ψ : ℝ → ℝ)
    (X : Data) (hX : X.K = K0)
    (hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hflat : ∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i)
    (hθ : ∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)
    (hL : 0 ≤ Real.log x) (hY1 : 1 ≤ Y) (hYf : BFirst K0 hK0 X hX ≤ cY * Y)
    (hYθ : Real.log Y ≤ cθ * Real.log x ^ θ)
    (hηm : ∀ t, |η0 t| ≤ ηm) (hη0 : ∀ t, (t < 1 ∨ 4 < t) → η0 t = 0) :
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ
        { X with J := ⌊Real.log x ^ κ⌋₊ } hX ⟨Y, 1, η0, ψ, cmpM1 (Real.log x) A0 Y⟩ ∧
      ({ X with J := ⌊Real.log x ^ κ⌋₊ } : Data).J = ⌊Real.log x ^ κ⌋₊ :=
  ⟨⟨⟨hband, hsp, hflat, Nat.floor_le (Real.rpow_nonneg hL κ), hY1, hYf⟩, hθ, hYθ, rfl, hηm, hη0, rfl⟩, rfl⟩

end EngAsmCheck

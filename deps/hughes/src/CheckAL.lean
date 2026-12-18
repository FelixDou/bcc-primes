import AuditAL
import AuditArcs
import AuditMS

/-!
Audit of ArcL2: shape checks against the target shapes, compositions
with the audited proofs of MeanValue, ZetaSum and Mellin, and a live instance.
-/
namespace CheckAL

open ArcsAL

example : MvMaj = (ArcsMV.MV → MvMajBody) := rfl
example : ArcL2 = (ArcsZS.ZBody → ArcsZS.S2Body → ArcsMS.MellinBody → ArcsMV.MV → ArcL2Body) := rfl

/-- (eq:mvmaj), log form, with no hypothesis left. -/
theorem mvmaj : MvMajBody := AuditAL.n9 AuditMV.n4

/-- The reduced (eq:arcL2) from Ford's Theorem 1 (both inequalities), Khale's zero-free region and
Iwaniec–Kowalski (5.80), and nothing else. -/
theorem arcl2_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcL2Body :=
  fun hF hk hf hs =>
    AuditAL.n10 (AuditArcs.zbody_of_ford hF) AuditArcs.s2body
      (AuditMS.n9 (AuditMS.n7 hk hf hs (AuditMS.n10 hk hf))) AuditMV.n4

/-- The conjugate of an admissible coefficient is admissible (for `Q_2` in the downstream module). -/
theorem admConj : ArcsALPins.AdmConj := AuditAL.n14.2.2.2.2.2.1

/-- Live instance: the bound of `ArcL2Body` applies, at the `C_♭` it requires, to data with a positive
integral. So the hypotheses of `ArcL2Body` are consistent exactly where the theorem is used. -/
theorem live (h : ArcL2Body) (Bq Bt C Ad κ ϑ cX : ℝ) (hBq : 0 < Bq) (hBt : 0 < Bt) (hC : 0 ≤ C)
    (hAd : 0 < Ad) (hκ : 0 < κ) (hκ1 : κ < 1) (hϑ : 0 < ϑ) (hϑ1 : ϑ < 1) (hcX : 0 < cX) :
    ∃ (K x M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
      (α β : ℤ → ℂ),
      (0 < ∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
          ‖ArcsMV.Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ∧
      (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
          ‖ArcsMV.Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
        K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) := by
  obtain ⟨Cflat0, h1⟩ := h Bq Bt C Ad κ ϑ cX hBq hBt hC hAd hκ hκ1 hϑ hϑ1 hcX
  obtain ⟨K, x0, h2⟩ := h1 (max Cflat0 1) (le_max_left _ _)
  obtain ⟨x, hx, M, N, P, u, q, s0, χm, χk, Pset, w, α, β, hq3, hq, hs2, hs, -, hM, hN, hMN, hP, hlogP,
      hPset, hw, hA, hβs, hβ, hpos⟩ :=
    AuditAL.n12 Bq Bt C κ ϑ cX (max Cflat0 1) hBq hBt hC hκ hκ1 hϑ hϑ1 hcX (le_max_right _ _) x0
  exact ⟨K, x, M, N, P, u, q, s0, χm, χk, Pset, w, α, β, hpos,
    h2 x hx M N P u q s0 χm χk Pset w α β (by omega) hq (by omega) hs hM hN hMN hP hlogP hPset hw hA
      hβs hβ⟩

end CheckAL

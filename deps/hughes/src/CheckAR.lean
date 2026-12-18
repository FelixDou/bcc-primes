import AuditAR
import CheckAL
import Bridge

/-!
Audit of ArcRed: statements under the original names (through the `rfl`
equalities of `Bridge.lean`), shape checks, compositions with the audited proofs of ArcL2,
MeanValue, ZetaSum and Mellin, and a live instance.
-/
namespace CheckAR

/-! The three targets, the non-vacuity statement and the pins, under the original names. -/

theorem arcL2B : ArcsMJ.ArcL2B := Eq.mp AuditRecut.b13 AuditAR.n70
theorem kerInv : ArcsMJ.KerInv := Eq.mp AuditRecut.b22 AuditAR.n72
theorem arcInt : ArcsMJ.ArcInt := Eq.mp AuditRecut.b7 AuditAR.n71
theorem nonVacB : ArcsMJ.NonVacB := Eq.mp AuditRecut.b24 AuditAR.n73
theorem pins : ArcsMJPins.Pins := Eq.mp AuditRecut.b36 AuditAR.n74

/-! Shapes, in the original names. -/

example : ArcsMJ.ArcL2B = (ArcsAL.ArcL2Body → ArcsMJ.ArcL2BBody) := rfl
example : ArcsMJ.ArcInt = (ArcsAL.MvMajBody → ArcsMJ.ArcL2BBody → ArcsMJ.ArcIntBody) := rfl

/-- (eq:arcL2) as printed, with `B_λ`, from Ford's Theorem 1 (both inequalities), Khale's zero-free region and
Iwaniec–Kowalski (5.80), and nothing else. -/
theorem arcl2b_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcsMJ.ArcL2BBody :=
  fun hF hk hf hs => arcL2B (CheckAL.arcl2_inputs hF hk hf hs)

/-- The bound for (eq:arcint) from the same four statements. -/
theorem arcint_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcsMJ.ArcIntBody :=
  fun hF hk hf hs => arcInt CheckAL.mvmaj (arcl2b_inputs hF hk hf hs)

/-- The fit of the kernel at the scale `L^{Bd}` (a plan statement of the formalization; no hypothesis). -/
theorem arcIntFit : ArcsFold.ArcsMJ.ArcIntFit := AuditAR.n82

/-- The uniform fit (the supplemental statement: `CF` fixed before `C_♭` and the data), from the same four
statements. It exists under the `ArcsFold` names only. -/
theorem uniformFit_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcsFold.ArcsMJ.UniformFitBody :=
  fun hF hk hf hs => AuditAR.n94 (Eq.mpr AuditRecut.b9 (arcint_inputs hF hk hf hs))

open ArcsFold.Dirty ArcsFold.ArcsAL ArcsFold.ArcsMJ in
/-- Live instance: the bound of `ArcL2BBody` applies, at the `C_♭` it requires, to the data of `NonVacB`, whose
integral is positive. So the hypotheses of `ArcL2BBody` are consistent where the theorem is used. -/
theorem live (h : ArcsFold.ArcsMJ.ArcL2BBody) (Bq Bt Bm C Ad cX : ℝ) (hBq : 0 < Bq) (hBt : 0 < Bt)
    (hBm : 0 < Bm) (hC : 0 ≤ C) (hAd : 0 < Ad) (hcX : 0 < cX) :
    ∃ (K x : ℝ) (X : Data) (k : Kern) (M N μ : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
      (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
      (0 < ∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
          ‖Bl X k.Y etaNV μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ∧
      (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
          ‖Bl X k.Y etaNV μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
        K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) := by
  have hEta := AuditAR.n74.2.2.2.2.2.2.1
  obtain ⟨Cflat0, h1⟩ := h 21 (by norm_num) 2 (1 / 10) (3 / 10) Bq Bt Bm C Ad 1 cX (1 / 32) etaNV
    hEta.2.2.2.1 hEta.2.2.2.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hBq hBt hBm hC hAd (by norm_num) hcX (by norm_num)
  obtain ⟨K, x0, h2⟩ := h1 (max Cflat0 1) (le_max_left _ _)
  obtain ⟨x, hx, X, hX, k, M, N, μ, q, s0, χm, χk, ρ, α, β, hRoot, -, -, hV, hq3, hq, hs2, hs, -, hM, hN,
      hMN, -, hμ, hρ, hA, hβs, hβ, hpos⟩ :=
    AuditAR.n73 Bq Bt Bm C cX (max Cflat0 1) hBq hBt hBm hC hcX (le_max_right _ _) x0
  exact ⟨K, x, X, k, M, N, μ, q, s0, χm, χk, ρ, α, β, hpos,
    h2 x hx X hX k M N μ q s0 χm χk ρ α β hRoot.1 hRoot.2.1 hV (by omega) hq (by omega) hs hM hN hMN hμ hρ
      hA (fun n hn => ⟨(hβs n hn).1, (hβs n hn).2.1⟩) hβ⟩

end CheckAR

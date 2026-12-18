import AuditMJ
import CheckAR
import MajProbe

/-!
Audit of MajArcs: the target, its composition with the audited proofs of the earlier
stages (ArcRed and below, Headline for the measure of the arcs), the same statement over
the original names (through `MajProbe`), and a fit check.
-/
namespace CheckMJ

/-- The target (`MajFoldDefs`) assembled from the constituent declarations. -/
theorem maj : ArcsFold.ArcsMJ.Maj := AuditMJ.n12

example : ArcsFold.ArcsMJ.Maj =
    (ArcsFold.ArcsMJ.ArcIntFit → ArcsFold.ArcsMJ.ArcIntBody → ArcsFold.ArcsMJ.ArcMeas →
      ArcsFold.ArcsMJ.MajBody) := rfl

/-- The pins of step 1 and the positivity of the measure of the arcs. -/
theorem pins : ArcsFold.MajFoldPins.Pins := AuditMJ.n16
theorem arcsNonEmpty : ArcsFold.ArcsMJ.ArcsNonEmpty := AuditMJ.n37

/-- The bound for `Q_Y^{ξ,maj}` (line 1081, end) from Ford's Theorem 1 (both inequalities), Khale's zero-free
region and Iwaniec–Kowalski (5.80), and nothing else. The three hypotheses of `Maj` are discharged by
`CheckAR.arcIntFit` (no input), `CheckAR.arcint_inputs` and the measure lemma of Headline. -/
theorem majBody_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcsFold.ArcsMJ.MajBody :=
  fun hF hk hf hs =>
    maj CheckAR.arcIntFit (Eq.mpr AuditRecut.b9 (CheckAR.arcint_inputs hF hk hf hs)) MajProbe.arcMeas

/-- The same over the original frozen names (`EngineHead.QMaj`, `EngineRoot.RootHyp`, `ArcsAL.Adm`). -/
theorem majBodyOrig_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → MajProbe.MajBodyOrig :=
  fun hF hk hf hs => Eq.mp MajProbe.majBody (majBody_inputs hF hk hf hs)

open ArcsFold.Dirty ArcsFold.ArcsAL ArcsFold.ArcsMJ ArcsFold.EngineHead in
/-- Fit check under the four inputs: the bound applies, at the `C_♭` it requires and with `Ch`, `x0` fixed
first, to the data of the audited `NonVacB` with `α` and `β` not identically zero. -/
theorem live_inputs (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (C E cX : ℝ) (hC : 0 ≤ C) (hE : 0 < E) (hcX : 0 < cX) (ν : ℤ) (hν : ν ≠ 0) :
    ∃ (Ch x : ℝ) (X : Data) (k : Kern) (M N : ℝ) (α β : ℤ → ℂ),
      (∃ m, α m ≠ 0) ∧ (∃ s, β s ≠ 0) ∧
      ‖QMaj X k (Real.log x) 2 ν M N (fun _ => 1) α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E) :=
  MajProbe.live (majBody_inputs hF hk hf hs) C E cX hC hE hcX ν hν

end CheckMJ

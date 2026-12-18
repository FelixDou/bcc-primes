import BoxDefs

/-! B1 root, the paper lines 749-756, in the every-Y>=1 target form.
The second conjunct exposes the precise Dirty.Test1/IsOmission interface for B2.
No shortest-vector or reduced-basis assertion is assumed as a hypothesis.
-/
namespace Box

def B1 : Prop :=
  (∀ (X : Dirty.Data) (zStar : X.Zz.Pos) (Y Ct : ℝ) (D : ℕ),
    1 ≤ Y → 0 ≤ Ct → 1 ≤ D → FirstTest X zStar D Y →
      LatticeFacts Y (alpha X zStar D) ∧ BoxExists X zStar D Y Ct) ∧
  (∀ (X : Dirty.Data) (k : Dirty.Kern) (s : Reg.State (Dirty.setup X))
      (Ct : ℝ) (D : ℕ),
    1 ≤ k.Y → 0 ≤ Ct → 1 ≤ D →
    Dirty.Test1 X k s → Dirty.IsOmission X (Reg.grp s) D →
    k.d0 ≤ (D : ℝ) → (D : ℝ) < 2 * k.d0 →
      LatticeFacts k.Y (alpha X (Reg.pos s) D) ∧
      BoxExists X (Reg.pos s) D k.Y Ct)

end Box

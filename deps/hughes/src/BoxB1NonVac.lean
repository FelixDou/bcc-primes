import BoxDefs

/-! B1 non-vacuity, independent of the root: Y=1024, Ct=1, D=2,
rho=-1/10, Zz={(1,0),(1,2)}, all companions (0,1), K=J=1,
one band {2,3}, G the full band, and d0=2. Both omissions 2 and 3
pass the first test. No proof of fixture validity is hidden in a definition.
-/
namespace Box

def B1NonVac : Prop :=
  ∃ (X : Dirty.Data) (zStar : X.Zz.Pos) (s : Reg.State (Dirty.setup X)),
    X.K = 1 ∧ X.J = 1 ∧ (∀ i, X.band i = {2, 3}) ∧ (∀ i, X.w i = 0) ∧
    X.ρ = -(1 : ℝ) / 10 ∧ X.Zz.points = fixturePoints ∧
    (∀ z : X.Zz.Pos, Count.w_z X.W z = (0, 1)) ∧
    zStar.val = Count.e1 ∧ Reg.pos s = zStar ∧ Reg.grp s = Finset.univ ∧
    Count.r_z X.W zStar = (1 : ℝ) / 10 ∧
    alpha X zStar 2 = (1 : ℝ) / 5 ∧
    fixtureKern.Y = 1024 ∧ 1 ≤ fixtureKern.Y ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℕ) ≤ 2 ∧
    Dirty.Test1 X fixtureKern s ∧ Dirty.IsOmission X (Reg.grp s) 2 ∧
    fixtureKern.d0 ≤ (2 : ℝ) ∧ (2 : ℝ) < 2 * fixtureKern.d0 ∧
    FirstTest X zStar 2 fixtureKern.Y ∧
    InStrip X zStar 2 fixtureKern.Y 1 Count.e1 ∧
    InStrip X zStar 2 fixtureKern.Y 1 (1, 2) ∧
    Count.e1 ≠ (1, 2)

end Box

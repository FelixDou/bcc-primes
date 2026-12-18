import RootDefs

namespace EngineRoot
open Reg Count Dirty Engine Matrix

open Classical in
/-- Closed conclusions specifying list compatibility, kernel convention, finite values,
completion independence, integer-root compatibility, and totalized boundary values. -/
def Pins : Prop :=
  (∀ (X : Data) (x y : State (setup X)),
    (JoinedG X (grp x) (grp y) ↔ Joined (setup X) x y) ∧
    DprodG X (grp x) (grp y) = Dprod X x y ∧
    aprodG X (grp x) (grp y) = aprod X x y ∧
    bprodG X (grp x) (grp y) = bprod X x y) ∧
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B),
    KK X k L A0 ν A B x y = kNuRaw X k ν A B x y - kNuComp X k L A0 ν A B x y ∧
    KK X k L A0 ν A B x y =
      if JoinedG X (grpA x) (grpA y) then
        (edgeC X : ℂ) * PsiNu k L A0 ν (posA x) (posA y)
          (DprodG X (grpA x) (grpA y)) (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
      else 0) ∧
  boxPts (1/16) 1 = {(1,1), (1,2)} ∧
  (∃ (X : Data) (x : AState X (1/8) 1),
    X.K = 1 ∧ X.J = 0 ∧ (∀ i, X.band i = {2}) ∧ (∀ i, X.w i = 0) ∧ X.ρ = 0 ∧
    X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0,1)) ∧
    posA x = (2,1) ∧ (grpA x).card = 1 ∧ (∀ q ∈ grpA x, val q = 2)) ∧
  (∀ (X : Data) (k : Kern) (ν : ℤ) (P : Vec) (G : Finset (Site X)) (c d : ℤ),
    Primitive P → 0 < P.1 → P.1*d-P.2*c=1 →
    (GoodA X k ν P G ↔ Test1r X k G (-(ν:ℝ)*c/P.1) ∧ Test2r X G (-(ν:ℝ)*c/P.1))) ∧
  (∀ (ν u c v d : ℤ) (A B : ℝ) (z : Vec),
    A ≠ 0 → B ≠ 0 → u ≠ 0 → u*d-v*c=1 →
    gEr ν A B ((u:ℝ)/A) ((v:ℝ)/B) ((c:ℝ)/u) z =
      (((gE ν u c v d z).1:ℝ), ((gE ν u c v d z).2:ℝ))) ∧
  Zset 1 1 1 1 1 1 0 = {(1,-1), (1,0)} ∧
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ),
    momentA X k L A0 ν A B 0 = ((C (setup X)^2 : ℝ):ℂ) * Fintype.card (AState X A B)) ∧
  MeasureTheory.volume rootBox = 15 ∧
  boxPts 0 1 = {(0,1)} ∧ boxPts (1/16) 0 = {(1,0)} ∧ boxPts 0 0 = ∅ ∧
  (∀ A B : ℝ, A < 0 ∨ B < 0 → boxPts A B = ∅) ∧
  boxPts (1/10) (3/4) = {(1,1)} ∧ boxPts (1/100) 1 = ∅ ∧
  (∀ (ν : ℤ) (A B T s t0 r : ℝ), T < 1 → Zset ν A B T s t0 r = ∅) ∧
  (∀ (ν : ℤ) (A B s t0 r : ℝ) (z : Vec), A*s=0 →
    gEr ν A B s t0 r z = (0, B*t0*tau ((ν:ℝ)*r) z)) ∧
  (∀ (ν : ℤ) (A B T s t0 r : ℝ), 0 < A → A*s=0 → Zset ν A B T s t0 r = ∅) ∧
  Zset 1 0 1 1 1 1 0 = {(1,-1),(1,0),(1,1)} ∧
  (∀ (X : Data) (A B : ℝ), (∃ i : Fin X.K, (P X i).card < X.J+1) → IsEmpty (AState X A B)) ∧
  (∀ (X : Data), (∃ i : Fin X.K, Vb X i = 0) → edgeC X = 0) ∧
  (∀ (ν : ℤ) (P : Vec), P.1=0 → -(ν:ℝ)*(3:ℤ)/P.1=0) ∧
  (∀ q : ℝ, (0:ℝ)/q = 0) ∧ (∀ q : ℝ, q/0=0) ∧
  (0:ℝ)^(0:ℝ)=1 ∧ (0:ℝ)^(1/5:ℝ)=0 ∧ (0:ℝ)^(-7/10:ℝ)=0 ∧
  (0:ℝ)^(-1/20:ℝ)=0 ∧ (0:ℝ)^(-1/4000:ℝ)=0 ∧
  (⌊(-1:ℝ)⌋₊ : ℕ)=0 ∧ (⌈(-1:ℝ)⌉₊ : ℕ)=0 ∧
  (⌊(3/2:ℝ)⌋₊ : ℕ)=1 ∧ (⌈(3/2:ℝ)⌉₊ : ℕ)=2 ∧
  (7:ℤ)/0=0 ∧ (7:ℤ)/2=3 ∧ (-7:ℤ)/2 = -4

end EngineRoot

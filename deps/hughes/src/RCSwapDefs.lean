import RCCoreDefs

namespace RootcountCPlan
open scoped BigOperators

def swapTuple (q : Quad) : Quad := (q.2.2.1,q.2.2.1-q.2.2.2,q.1,q.1-q.2.1)

def SwappedClass {S : ℕ} (g0 g1 : SL S) : Prop :=
  g1 0 0 = g0 1 0 ∧ g1 0 1 = g0 1 0-g0 1 1 ∧
  g1 1 0 = g0 0 0 ∧ g1 1 1 = g0 0 0-g0 0 1

def innerLeft (_a b _δ : ℝ) : ℝ := 1-b

def innerRight (a b δ : ℝ) : ℝ := max (1-b) (1-a-δ)

def outerLeft (_a b δ : ℝ) : ℝ := max 0 (1-b-δ)

def outerRight (a _b _δ : ℝ) : ℝ := 1-a

def inner (a b δ : ℝ) : Set ℝ := Set.Ioo (innerLeft a b δ) (innerRight a b δ)

def outer (a b δ : ℝ) : Set ℝ := Set.Icc (outerLeft a b δ) (outerRight a b δ) ∩ Set.Ico 0 1

def SwapPins : Prop :=
  swapTuple (1,0,1,1) = (1,0,1,1) ∧
  swapTuple (2,1,3,2) = (3,1,2,1) ∧
  swapTuple (3,1,2,1) = (2,1,3,2) ∧
  SwappedClass (1 : SL 1) 1 ∧
  (∀ S : ℕ, SwappedClass (1 : SL S) (1 : SL S) → (1 : ZMod S) = 0) ∧
  innerLeft 0 1 0 = 0 ∧ innerRight 0 1 0 = 1 ∧
  outerLeft 0 1 0 = 0 ∧ outerRight 0 1 0 = 1 ∧
  inner (1/2) (1/2) (1/4) = ∅ ∧
  inner 0 1 2 = ∅ ∧ outerLeft 0 1 2 = 0 ∧
  outerRight 0 1 2 = 1 ∧
  (1-(1 : ℝ)/2-1/(2*3)) = (3-2)/3


end RootcountCPlan

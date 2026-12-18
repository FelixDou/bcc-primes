import CountDefs

/-!
T1, the paper line 650 and (eq:count), lines 651-653.
The two named assertions form one closed target `Count.T1`.
The determinant-one condition is the sole condition on the arbitrary `w`.
No nonvanishing, positivity, representation, or counting fact is assumed.
-/

namespace Count

def Representation : Prop :=
  ∀ (rho : ℝ) (P : PositionSet rho) (z : Vec), z ∈ P.points →
    ∀ (w : Vec), det z w = 1 → ∀ (j : ℤ) (z' : Vec),
      z' ∈ P.points → det z z' = j →
        ∃ h : ℤ, z' = j • w + h • z ∧
          (h : ℝ) + (j : ℝ) * r rho z w = tau rho z' / tau rho z

/-- The counting assertion is independent of any choice of companion. -/
def CountBound : Prop :=
  ∀ (rho : ℝ) (P : PositionSet rho) (z : Vec), z ∈ P.points →
    ∀ j : ℤ, (detFiber P z j).card ≤ 16

def T1 : Prop := Representation ∧ CountBound

end Count

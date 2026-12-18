import RootcountDefs

namespace RootcountCPlan
open scoped BigOperators

abbrev Quad := ℤ × ℤ × ℤ × ℤ

abbrev SL (S : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod S)

def Between (a b : ℝ) (I : Set ℝ) : Prop := Set.Ioo a b ⊆ I ∧ I ⊆ Set.Icc a b

def Interval (a b : ℝ) (J : Set ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ Set.Ioo a b ⊆ J ∧
    J ⊆ Set.Icc a b ∧ J ⊆ Set.Ico 0 1

structure Data where
  A : ℝ
  B : ℝ
  hA : 2 ≤ A
  hB : 2 ≤ B
  S : ℕ
  hS : Squarefree S
  g0 : SL S
  a1 : ℝ
  b1 : ℝ
  a2 : ℝ
  b2 : ℝ
  a3 : ℝ
  b3 : ℝ
  ha1 : 1 ≤ a1
  hab1 : a1 ≤ b1
  hb1 : b1 ≤ 16
  ha2 : 1 ≤ a2
  hab2 : a2 ≤ b2
  hb2 : b2 ≤ 16
  ha3 : 0 ≤ a3
  hab3 : a3 ≤ b3
  hb3 : b3 ≤ 1
  I1 : Set ℝ
  I2 : Set ℝ
  I3 : Set ℝ
  hI1 : Between a1 b1 I1
  hI2 : Between a2 b2 I2
  hI3 : Between a3 b3 I3
  hI3unit : I3 ⊆ Set.Ico 0 1

noncomputable def mainTerm (D : Data) : ℝ :=
  D.A*D.B*(D.b1-D.a1)*(D.b2-D.a2)*(D.b3-D.a3) /
    (Real.pi^2/6 * (Nat.card (SL D.S) : ℝ))

noncomputable def errorScale (D : Data) : ℝ :=
  D.A*D.B*(D.S : ℝ)^2*(min D.A D.B)^(-(1/100 : ℝ))

def roots (D : Data) : Set Quad := RootSet D.A D.B D.S D.g0 D.I1 D.I2 D.I3

def fiber (B : ℝ) (u S : ℕ) (g0 : SL S) (I2 I3 : Set ℝ) : Set (ℤ × ℤ × ℤ) :=
  {q | ((u : ℤ),q.1,q.2.1,q.2.2) ∈ RootSet 1 B S g0 Set.univ I2 I3}

noncomputable def uRange (D : Data) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊16*D.A⌋₊).filter
    (fun u => (u : ZMod D.S) = D.g0 0 0 ∧ (u : ℝ)/D.A ∈ D.I1)

noncomputable def sampleData : Data where
  A := 2
  B := 2
  hA := by norm_num
  hB := by norm_num
  S := 1
  hS := by simp
  g0 := 1
  a1 := 1
  b1 := 1
  a2 := 3/2
  b2 := 3/2
  a3 := 0
  b3 := 1
  ha1 := by norm_num
  hab1 := le_rfl
  hb1 := by norm_num
  ha2 := by norm_num
  hab2 := le_rfl
  hb2 := by norm_num
  ha3 := le_rfl
  hab3 := by norm_num
  hb3 := le_rfl
  I1 := Set.Icc 1 1
  I2 := Set.Icc (3/2) (3/2)
  I3 := Set.Ico 0 1
  hI1 := ⟨Set.Ioo_subset_Icc_self, Set.Subset.rfl⟩
  hI2 := ⟨Set.Ioo_subset_Icc_self, Set.Subset.rfl⟩
  hI3 := ⟨fun _ hx => ⟨hx.1.le,hx.2⟩, fun _ hx => ⟨hx.1,hx.2.le⟩⟩
  hI3unit := Set.Subset.rfl

def CorePins : Prop :=
  Nonempty Data ∧ (2,1,3,2) ∈ roots sampleData ∧
  (1,3,2) ∈ fiber 2 2 1 1 (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) ∧
  (0,2,1) ∈ fiber 2 1 1 1 (Set.Icc 1 1) (Set.Ico 0 1) ∧
  uRange sampleData = {2} ∧
  mainTerm sampleData = 0 ∧
  errorScale sampleData = 4 * (2 : ℝ)^(-(1/100 : ℝ)) ∧
  0 < errorScale sampleData ∧
  Between 1 1 (Set.Icc 1 1) ∧ Between 1 1 (Set.Ioo 1 1) ∧
  (1 : ℝ)^(-(1/100 : ℝ)) = 1 ∧ (0 : ℝ)^(-(1/100 : ℝ)) = 0


end RootcountCPlan

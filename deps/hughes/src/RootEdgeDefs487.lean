import RootTargets461
import RootEdges461
import RootDecompDefs479

/- E-specific objects. Imported frozen objects are reused byte for byte.
All binding finite/edge pins are conclusions of DefsPins below, awaiting audit and proof. -/
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

structure Fixed where
  ν : ℤ
  K0 : ℕ
  hK0 : 1 ≤ K0
  c : ℝ
  κ : ℝ
  θ : ℝ
  A0 : ℝ
  Cflat : ℝ
  cY : ℝ
  cθ : ℝ
  ηm : ℝ
  ψm : ℝ
  T0 : ℝ
  ψ : ℝ → ℝ

def Valid (F : Fixed) : Prop :=
  F.ν ≠ 0 ∧ 2 ≤ F.c ∧ 0 < F.κ ∧ 0 < F.θ ∧ 2 * F.θ + 3 * F.κ < 1 ∧
  1 ≤ F.A0 ∧ 30 * F.κ * (F.K0 : ℝ) + 1 ≤ F.Cflat ∧ 0 < F.cY ∧ 0 < F.cθ ∧
  (∀ t, |F.ψ t| ≤ F.ψm) ∧ (∀ t, F.T0 < |t| → F.ψ t = 0)

def At (F : Fixed) (x : ℝ) (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ) : Prop :=
  RootHyp F.K0 F.hK0 F.c F.κ F.θ F.A0 F.Cflat F.cY F.cθ F.ηm (Real.log x) F.ψ X hX k ∧
  x ^ (1 / 6 : ℝ) ≤ A ∧ x ^ (1 / 6 : ℝ) ≤ B

def active (X : Data) (k : Kern) : Prop := ¬ NoOmissionWindow461 X k
noncomputable def U (F : Fixed) : ℝ := max F.T0 0
noncomputable def v (F : Fixed) : ℝ := |(F.ν : ℝ)|
noncomputable def cp (F : Fixed) : ℝ := 32 + 16384 * v F * U F
noncomputable def size (F : Fixed) (k : Kern) : ℝ := cp F * k.d0 * k.Y
noncomputable def sumConstant (F : Fixed) : ℝ := 64 * (2 * U F + 1) * F.ηm ^ 2 * max F.ψm 0
noncomputable def f (F : Fixed) (X : Data) (hX : X.K = F.K0) : ℝ := BFirst F.K0 F.hK0 X hX

/-- `comp=false` selects raw. `rev=true` reverses both positions AND entering/leaving primes. -/
noncomputable def modelK (k : Kern) (comp rev : Bool) (z z' : Vec) (D a b : ℕ) : ℂ :=
  if rev then
    if comp then PsiComp k z' z D b a else PsiRaw k z' z D b a
  else if comp then PsiComp k z z' D a b else PsiRaw k z z' D a b

noncomputable def arithK (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (comp rev : Bool) (s t : AState X A B) : ℂ :=
  if rev then
    if comp then kNuComp X k L A0 ν A B t s else kNuRaw X k ν A B t s
  else if comp then kNuComp X k L A0 ν A B s t else kNuRaw X k ν A B s t

open Classical in
noncomputable def oneMass (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (comp rev : Bool) : ℝ :=
  C (setup X) ^ 2 * ∑ s : AState X A B, ∑ t : AState X A B,
    ‖arithK X k L A0 ν A B comp rev s t‖ *
      (if GoodA X k ν (posA s) (grpA s) then (0 : ℝ) else 1)

def bad (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) : Prop :=
  ¬ (Test1r X k G r ∧ Test2r X G r)
def badRoot (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site X)) (r : ℝ) : Prop :=
  bad X k G (-(ν : ℝ) * r)

abbrev Key (X : Data) := Vec × Finset (Site X) × Finset (Site X)
open Classical in
noncomputable def lists (X : Data) : Finset (Finset (Site X)) := by
  classical
  exact (Finset.univ : Finset (Finset (Site X))).filter (fun G => IsG (setup X) G)
open Classical in
noncomputable def keys (X : Data) (ν : ℤ) (T : ℝ) : Finset (Key X) :=
  (((boxT T).filter (Cnu ν)) ×ˢ (lists X ×ˢ lists X)).filter (fun p =>
    JoinedG X p.2.1 p.2.2 ∧
    ∀ q ∈ p.2.1 ∩ p.2.2, lineP (val q) e1 = lineP (val q) p.1)

noncomputable def weight (X : Data) (k : Kern) (comp rev : Bool) (p : Key X) : ℝ :=
  ‖(edgeC X : ℂ) * modelK k comp rev e1 p.1 (DprodG X p.2.1 p.2.2)
      (aprodG X p.2.1 p.2.2) (bprodG X p.2.1 p.2.2)‖
noncomputable def densG (X : Data) (G : Finset (Site X)) : ℝ :=
  ∏ q ∈ G, ((val q : ℝ) + 1)⁻¹
noncomputable def density (X : Data) (p : Key X) : ℝ := densG X (p.2.1 ∪ p.2.2)
noncomputable def primes (X : Data) (p : Key X) : Finset ℕ := (p.2.1 ∪ p.2.2).image val
noncomputable def modulus (X : Data) (p : Key X) : ℕ := RootDecomp479.modulus (primes X p)

def region (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ rootBox ∧ InW A B (gEr ν A B q.1 q.2.1 q.2.2 p.1) ∧
    badRoot X k ν p.2.1 q.2.2}
def linesAt (X : Data) (ν : ℤ) (p : Key X) (Q : Vec) : Prop :=
  (∀ q ∈ p.2.1, ellP (val q) ν Q.1 (cOf Q) = lineP (val q) e1) ∧
  (∀ q ∈ p.2.2, ellP (val q) ν Q.1 (cOf Q) = lineP (val q) p.1)
open Classical in
noncomputable def count (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) : ℕ :=
  ((boxPts A B).filter (fun Q =>
    ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∈ region X k ν A B p ∧
      linesAt X ν p Q)).card

open Classical in
noncomputable def model (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (comp rev : Bool)
    (q : ℝ × ℝ × ℝ) : ℝ :=
  C (setup X) ^ 2 * ∑ p ∈ keys X ν T, weight X k comp rev p * density X p *
    (if q ∈ region X k ν A B p then (1 : ℝ) else 0)
noncomputable def modelIntegral (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (comp rev : Bool) : ℝ :=
  ∫ q in rootBox, model X k ν A B T comp rev q

noncomputable def H (X : Data) (c : ℝ) : ℝ := ∑ i : Fin X.K, c * X.w i
noncomputable def rootBound (X : Data) (k : Kern) (ν : ℤ) (c : ℝ) : ℝ :=
  2 + 2 * ((X.J : ℝ) + 1) ^ X.K * k.Y ^ (1 / 5 : ℝ) *
    (|(ν : ℝ)| * Real.exp ((X.J : ℝ) * H X c) * k.Y ^ (1 / 5 : ℝ) + 1) +
  2 * 2 ^ X.K * ((X.J : ℝ) + 1) ^ (2 * X.K) * Real.exp (2 * H X c) *
    (|(ν : ℝ)| * Real.exp (((X.J : ℝ) + 1) * H X c) + 1)
noncomputable def boundary (X : Data) (k : Kern) (ν : ℤ) (c T : ℝ) : ℝ :=
  10240 * (|(ν : ℝ)| * T + 1) + 30 * rootBound X k ν c

def BadCuts (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site X)) (cuts : Finset ℝ) : Prop :=
  ∀ r r' : ℝ, r ∈ Set.Ico 0 1 → r' ∈ Set.Ico 0 1 →
    (∀ b ∈ cuts, b < min r r' ∨ max r r' < b) →
    (badRoot X k ν G r ↔ badRoot X k ν G r')

noncomputable def u (F : Fixed) : ℝ := F.θ + F.κ
noncomputable def alpha : ℝ := 16 / 15
noncomputable def CT (F : Fixed) : ℝ := Real.log (cp F) + alpha + F.cθ
noncomputable def W (F : Fixed) : ℝ := max 1 (F.ηm ^ 2 * max F.ψm 0)
noncomputable def CM (F : Fixed) : ℝ := 3 * alpha + 2 * Real.log 3 + 2 * CT F + Real.log (W F)
noncomputable def D1 (F : Fixed) : ℝ :=
  F.K0 * Real.log 2 + F.K0 * F.κ / (Real.exp 1 * u F) + alpha + 2 * F.cθ / 5
noncomputable def D2 (F : Fixed) : ℝ :=
  3 * F.K0 * Real.log 2 + 2 * F.K0 * F.κ / (Real.exp 1 * u F) + 4 * alpha
noncomputable def CN (F : Fixed) : ℝ := Real.log (4 * v F + 6) + max (D1 F) (D2 F)
noncomputable def CB (F : Fixed) : ℝ :=
  Real.log (10240 * (v F + 1) + 30) + max (CT F) (CN F)

/-- Endpoint-aware cells. Fields are data only; admissibility is a separate conclusion. -/
structure Cell where
  a1 : ℝ
  b1 : ℝ
  a2 : ℝ
  b2 : ℝ
  a3 : ℝ
  b3 : ℝ
  I1 : Set ℝ
  I2 : Set ℝ
  I3 : Set ℝ

def Cell.set (Q : Cell) : Set (ℝ × ℝ × ℝ) := Q.I1 ×ˢ Q.I2 ×ˢ Q.I3
noncomputable def Cell.vol (Q : Cell) : ℝ := (Q.b1-Q.a1) * (Q.b2-Q.a2) * (Q.b3-Q.a3)
def Cell.valid (Q : Cell) : Prop :=
  1 ≤ Q.a1 ∧ Q.a1 ≤ Q.b1 ∧ Q.b1 ≤ 16 ∧
  1 ≤ Q.a2 ∧ Q.a2 ≤ Q.b2 ∧ Q.b2 ≤ 2 ∧
  0 ≤ Q.a3 ∧ Q.a3 ≤ Q.b3 ∧ Q.b3 ≤ 1 ∧
  Set.Ioo Q.a1 Q.b1 ⊆ Q.I1 ∧ Q.I1 ⊆ Set.Icc Q.a1 Q.b1 ∧
  Set.Ioo Q.a2 Q.b2 ⊆ Q.I2 ∧ Q.I2 ⊆ Set.Icc Q.a2 Q.b2 ∧
  Set.Ioo Q.a3 Q.b3 ⊆ Q.I3 ∧ Q.I3 ⊆ Set.Icc Q.a3 Q.b3 ∧ Q.I3 ⊆ Set.Ico 0 1 ∧
  MeasurableSet Q.I1 ∧ MeasurableSet Q.I2 ∧ MeasurableSet Q.I3

def cellUnion (cells : Finset Cell) : Set (ℝ × ℝ × ℝ) := {q | ∃ Q ∈ cells, q ∈ Q.set}


open Classical in
/-- Closed binding values for every new object. No theorem or proof is included.
The arbitrary seed X supplies only inherited position/companion fields; every
arithmetic field used by these pins is overwritten explicitly. -/
def DefsPins : Prop :=
  let F : Fixed := ⟨1, 1, Nat.le_refl 1, 2, 1/100, 2/5, 1, 2, 1, 1, 1, 0, 0, fun _ => 0⟩
  let kz : Kern := ⟨1, 0, fun _ => 0, fun _ => 0, cmpM1 1 1 1⟩
  let kp : Kern := ⟨1, 1, fun _ => 1, fun t => if t = 1 then 1 else 0,
    fun n => ((n + 2 : ℤ) : ℂ)⟩
  let km : Kern := {kp with ψ1 := fun t => if t = -1 then 1 else 0}
  let ku : Kern := ⟨1, 1, fun _ => 1, fun _ => 1, fun _ => 1⟩
  let Q : Cell := ⟨1,16,1,2,0,1,Set.Icc 1 16,Set.Icc 1 2,Set.Ico 0 1⟩
  -- Fixed/Valid and every scalar helper, with the T0<0 and u=0 junk values.
  Valid F ∧ ¬ Valid {F with ν := 0} ∧
  U F = 0 ∧ U {F with T0 := -1} = 0 ∧ v F = 1 ∧ cp F = 32 ∧
  size F kz = 0 ∧ size F ku = 32 ∧ sumConstant F = 0 ∧
  sumConstant {F with ψm := 1} = 64 ∧
  u F = 41/100 ∧ alpha = 16/15 ∧ CT F = Real.log 32 + 31/15 ∧ W F = 1 ∧
  CM F = 22/3 + 2 * Real.log 3 + 2 * Real.log 32 ∧
  D1 F = Real.log 2 + 1 / (41 * Real.exp 1) + 22/15 ∧
  D2 F = 3 * Real.log 2 + 2 / (41 * Real.exp 1) + 64/15 ∧
  CN F = Real.log 10 + 3 * Real.log 2 + 2 / (41 * Real.exp 1) + 64/15 ∧
  CB F = Real.log 20510 + Real.log 10 + 3 * Real.log 2 +
    2 / (41 * Real.exp 1) + 64/15 ∧
  D1 {F with κ := 0, θ := 0} = Real.log 2 + 22/15 ∧
  D2 {F with κ := 0, θ := 0} = 3 * Real.log 2 + 64/15 ∧
  -- Both reversal operations are visible: reverse positions AND a,b.
  modelK kp false false e1 (1,1) 1 2 3 = 1 ∧
  modelK kp false true e1 (1,1) 1 2 3 = 0 ∧
  modelK kp true false e1 (1,1) 1 2 3 = 2 ∧
  modelK kp true true e1 (1,1) 1 2 3 = 0 ∧
  modelK km false false e1 (1,1) 1 2 3 = 0 ∧
  modelK km false true e1 (1,1) 1 2 3 = 1 ∧
  modelK km true false e1 (1,1) 1 2 3 = 0 ∧
  modelK km true true e1 (1,1) 1 2 3 = 2 ∧
  (∀ comp rev : Bool, modelK kp comp rev e1 (1,1) 0 2 3 = 0 ∧
    modelK ku comp rev e1 e1 0 1 1 = 0 ∧
    modelK {kp with Y := 0} comp rev e1 (1,1) 1 2 3 = 0 ∧
    modelK {kp with d0 := 0} comp rev e1 (1,1) 1 2 3 = 0) ∧
  modelK {ku with Y := 0} false false e1 (1,1) 1 2 3 = 1 ∧
  -- Endpoint-aware cell objects; singleton cells have volume zero, not empty set.
  Q.set = rootBox ∧ Q.vol = 15 ∧ Q.valid ∧ cellUnion {Q} = rootBox ∧
  cellUnion ∅ = ∅ ∧
  (let Q0 : Cell := ⟨1,1,1,1,0,0,{1},{1},{0}⟩
   Q0.set = {(1,1,0)} ∧ Q0.vol = 0 ∧ Q0.valid) ∧
  ¬ (Cell.valid {Q with I3 := Set.Icc 0 1}) ∧
  -- Pin arithK's four modes to the inherited kernels, including rev=true.
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (s t : AState X A B),
    arithK X k L A0 ν A B false false s t = kNuRaw X k ν A B s t ∧
    arithK X k L A0 ν A B false true s t = kNuRaw X k ν A B t s ∧
    arithK X k L A0 ν A B true false s t = kNuComp X k L A0 ν A B s t ∧
    arithK X k L A0 ν A B true true s t = kNuComp X k L A0 ν A B t s) ∧
  (∀ X : Data,
    let Xe : Data := {X with K := 1, J := 0, band := fun _ => ∅, w := fun _ => 0}
    let X0 : Data := {X with K := 0, J := 0, band := Fin.elim0, w := Fin.elim0}
    let pe : Key Xe := (e1, ∅, ∅)
    let p0 : Key X0 := (e1, ∅, ∅)
    -- Xe is a literal empty-band At-instance, not an asymptotic non-vacuity claim.
    At F (Real.exp 1) Xe rfl kz 2 2 ∧ f F Xe rfl = 1 ∧
    ¬ active Xe ku ∧ active X0 ku ∧
    lists Xe = ∅ ∧ lists X0 = {∅} ∧
    keys Xe 1 1 = ∅ ∧ (keys X0 1 1).card = 8 ∧
    keys X0 1 (1/2) = ∅ ∧ keys X0 1 (-1) = ∅ ∧
    pe.1 = e1 ∧ pe.2.1 = ∅ ∧ pe.2.2 = ∅ ∧
    weight Xe ku false false pe = 0 ∧ weight X0 ku false false p0 = 1 ∧
    densG Xe ∅ = 1 ∧ density Xe pe = 1 ∧ primes Xe pe = ∅ ∧ modulus Xe pe = 1 ∧
    ¬ bad Xe ku ∅ 0 ∧ ¬ badRoot Xe ku 0 ∅ 0 ∧
    bad X0 ku ∅ 0 ∧ badRoot X0 ku 1 ∅ 0 ∧
    region Xe ku 1 1 1 pe = ∅ ∧ region X0 ku 1 1 1 p0 = rootBox ∧
    linesAt Xe 1 pe (0,0) ∧ count Xe ku 1 1 1 pe = 0 ∧
    count X0 ku 1 1 1 p0 = 24 ∧ count X0 ku 1 0 0 p0 = 0 ∧
    region X0 ku 1 0 0 ((1,1), ∅, ∅) = rootBox ∧
    (∀ comp rev : Bool,
      model Xe ku 1 1 1 1 comp rev (1,1,0) = 0 ∧
      modelIntegral Xe ku 1 1 1 1 comp rev = 0 ∧
      oneMass Xe ku 0 1 1 1 1 comp rev = 0 ∧
      oneMass X0 kz 0 1 1 1 1 comp rev = 0 ∧
      (∀ s t : AState X0 1 1, arithK X0 kz 0 1 1 1 1 comp rev s t = 0)) ∧
    Nat.card (AState X0 1 1) = 24 ∧
    model X0 ku 1 1 1 1 false false (1,1,0) = 1 ∧
    modelIntegral X0 ku 1 1 1 1 false false = 15 ∧
    oneMass X0 ku 0 1 1 1 1 false false = 24 ∧
    H Xe 2 = 0 ∧ rootBound Xe ku 1 2 = 14 ∧ boundary Xe ku 1 2 0 = 10660 ∧
    BadCuts Xe ku 1 ∅ ∅ ∧ BadCuts X0 ku 1 ∅ ∅)

end RootEdge487

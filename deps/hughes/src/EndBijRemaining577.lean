import EndBijShared577

/-! Bij helper statements, paper lines 655, 889-947 and 1031.
Each Prop has its own graph node; this module groups statement declarations only.
No definition is duplicated in the registered frozen closure. -/
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

open Classical in
def Collapse : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
    (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) →
    ∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ * scaleSum X k L A0 ν M N σ α β j =
      listSum X k L A0 ν M N σ α β

open Classical in
def ListPair : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ),
    (∀ q q' : Site X, val q = val q' → q = q') →
    listSum X k L A0 ν M N σ α β = pairSum X k L A0 ν M N σ α β

open Classical in
def JoinedOmission : Prop :=
  ∀ (X : Data) (G G' : Finset (Site X)), IsG (setup X) G → IsG (setup X) G' → JoinedG X G G' →
    IsOmission X G (DprodG X G G')

open Classical in
def PsiOnRaw : Prop :=
  ∀ (k : Kern) (ν : ℤ) (a b : ℕ), ν ≠ 0 → 0 < k.Y →
    (∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) → (∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) →
    k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) ≠ 0 →
    k.ψ1 (-((((ν * ((a : ℤ) - b) : ℤ) : ℝ) / k.Y) / (ν : ℝ))) = 1

open Classical in
def Prim : Prop :=
  ∀ (d : ℕ) (m s : ℤ), Int.gcd (d : ℤ) s = 1 → (Int.gcd ((d : ℤ) * m) s = 1 ↔ Int.gcd m s = 1)

open Classical in
def FiberStates : Prop :=
  ∀ (X : Data) (A M N : ℝ) (G : Finset (Site X)) (F : ℤ → ℤ → ℂ),
    IsG (setup X) G → (∀ q q' : Site X, val q = val q' → q = q') → 0 < M → 0 < N →
    (∀ m s : ℤ, F m s ≠ 0 →
      M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
      (∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) ∧
      A ≤ ((prodG X G : ℤ) * m : ℤ) ∧ ((((prodG X G : ℤ) * m : ℤ)) : ℝ) ≤ 16 * A) →
    ∑ x ∈ Finset.univ.filter (fun x : AState X A N => grpA x = G),
        F ((posA x).1 / (prodG X G : ℤ)) (posA x).2 =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if Int.gcd m s = 1 then F m s else 0

open Classical in
def FiberKernel : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ) (G H : Finset (Site X)),
    ν ≠ 0 → 0 < k.Y → 0 < M → 0 < N →
    (∀ q q' : Site X, val q = val q' → q = q') →
    (∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) → (∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) →
    (∀ p : ℕ, ‖σ p‖ = 1) →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
    IsG (setup X) G → IsG (setup X) H →
    ((C (setup X) ^ 2 : ℝ) : ℂ) *
      (∑ x ∈ Finset.univ.filter
          (fun x : AState X (2 ^ j * k.Y * M) N => grpA x = G),
        ∑ y ∈ Finset.univ.filter
          (fun y : AState X (2 ^ j * k.Y * M) N => grpA y = H),
          fSig X (2 ^ j * k.Y * M) N σ α β x *
            KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y *
              (starRingEnd ℂ) (fSig X (2 ^ j * k.Y * M) N σ α β y)) =
    if JoinedG X G H ∧ (2 : ℝ) ^ j ≤ DprodG X G H ∧
        (DprodG X G H : ℝ) < 2 * 2 ^ j then
      ((C (setup X) ^ 2 * edgeC X * ((2 : ℝ) ^ j / (DprodG X G H : ℝ)) : ℝ) : ℂ) *
        sig σ (aprodG X G H) * (starRingEnd ℂ) (sig σ (bprodG X G H)) *
          Dprim k L A0 ν α β M N (aprodG X G H) (bprodG X G H)
    else 0

open Classical in
def JoinedTupleMass : Prop :=
  ∀ (X : Data) (F : ℕ → ℕ → ℂ),
    (∀ q q' : Site X, val q = val q' → q = q') →
    (∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
      ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) => IsG (setup X) H ∧ JoinedG X G H),
        (1 / (DprodG X G H : ℂ)) * F (aprodG X G H) (bprodG X G H)) =
    ∑ a : Tup X, ∑ b : Tup X, if Nat.Coprime (aval a) (aval b) then
      ((∏ i : Fin X.K,
        ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) * F (aval a) (aval b)
    else 0

end EngineEndPlan

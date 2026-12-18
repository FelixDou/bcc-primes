import MajFoldPlan
import APSplit839
import APUnits839
import APNormalize839
import APAnalytic839

namespace ArcPointGate839.Reduction
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory
noncomputable section

/-- Literal anonymous G from ArcPointBody, with eta and psi substituted. -/
def G (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℝ → ℂ :=
fun θ =>
                ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
                  ∑ a : Tup X, ∑ b : Tup X,
                    sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
                      ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
                      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                          let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
                          α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                            (ψ (-(((t : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                            Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                              ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))

/-- Literal left hand side of KernelSum, coordinates a,b,m1,k,r1,s. -/
def sixTerm (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        (χ 0) (aval a : ZMod q) * (χ 1) (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                (χ 2) ((m.toNat / d : ℕ) : ZMod q) * (χ 3) (kk : ZMod q) *
                (χ 4) ((r.toNat / d' : ℕ) : ZMod q) * (χ 5) (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0

/-- Remaining purely finite identity: phase parametrization, unique smooth part,
unit-group character expansion and reordering the eight finite sums. -/
def Reconstruction : Prop :=
  ∀ (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam θ : ℝ)
    (q : ℕ) (h' : ℤ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    0 < Y → 0 < M → 0 < N → ν ≠ 0 → 1 ≤ q →
    θ = (h' : ℝ) / q + lam / Y →
    (∀ a : Tup X, Nat.Coprime (aval a) q) →
    (∀ n : ℤ, β n ≠ 0 → 0 ≤ n ∧ Nat.Coprime n.toNat q) →
    ∃ (S : ℕ → ℕ → Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      (∀ d d', (S d d').card ≤ q^6) ∧ (∀ d d', ∀ χ ∈ S d d', ‖c d d' χ‖ ≤ 1) ∧
      G X Y M N η0 ψ ν ξ α β θ =
        ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ d ∈ ArcPointGate839.Split.parts q ⌊2*M⌋₊,
        ∑ d' ∈ ArcPointGate839.Split.parts q ⌊2*M⌋₊,
        ∑ χ ∈ S d d', c d d' χ * sixTerm X Y M N η0 ψ ν lam q d d' χ ξ α β

def H (X : Data) (Y M N : ℝ) (η0 : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  F (t / (M * N)) s *
    Qp X Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χ 1 (p : ZMod q))
      M N q d (χ 2) (χ 3) α β t *
    Qp X Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χ 0 (p : ZMod q))
      M N q d' (χ 4) (χ 5) (fun m => (starRingEnd ℂ) (α m))
        (fun n => (starRingEnd ℂ) (β n)) (s - t) *
    ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))

theorem sixTerm_kernel (hks : KernelSum)
    (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ)
    (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N) (hν : ν ≠ 0) (hq : 1 ≤ q)
    (hd : 1 ≤ d) (hdp : ∀ p ∈ d.primeFactors, p ∣ q)
    (hd' : 1 ≤ d') (hdp' : ∀ p ∈ d'.primeFactors, p ∣ q)
    (hV : ∀ i : Fin X.K, 0 < Vb X i) (hsq : ∀ a : Tup X, Squarefree (aval a))
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0)
    (hα : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hFi : Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1))
    (hInv : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
        ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
          F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
            (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H0 := H X Y M N η0 ν lam q d d' χ ξ α β F
    Integrable (fun p : ℝ × ℝ => H0 p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H0 s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H0 s t) ∧
      sixTerm X Y M N η0 ψ ν lam q d d' χ ξ α β =
        ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((Y*M*N : ℝ) : ℂ)^2 *
          ((M*N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H0 s t := by
  exact (hks X Y M N η0 ψ ν lam q d d' (χ 0) (χ 1) (χ 2) (χ 3) (χ 4) (χ 5)
    ξ α β F hY hM hN hν hq hd hdp hd' hdp' hV hsq hη hα hβ hFi hInv).2.2

end
end ArcPointGate839.Reduction

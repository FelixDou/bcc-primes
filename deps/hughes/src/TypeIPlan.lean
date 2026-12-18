import TypeIDefs

/-!
Frozen plan statements for TypeI. No proofs occur in this module.
The large-sieve statement is transcribed from the supplied plain-import port of
goldbach-lean a135b51f4fb001c427bab4ff0f49b4abbe781e3d, GLsMultiplicative.lean.
All stage objects below are imported from TypeIDefs, never redefined.

Separation uses the exact finite Fourier expansion of h <= min(H, hi / a)
on ZMod (2*H+1), minus the expansion with (lo-1)/a. It permits arbitrary
bounded separate factors, as required for the arbitrary coefficient sequences.
It uses neither a Perron error term nor a multiplicative property of a twist.
-/

namespace TypeIPlan

open Classical Finset
open TypeI Dirty

noncomputable section

/-- Exact type of the supplied multiplicative_large_sieve. -/
def LargeSieve : Prop :=
  ∀ {Q : ℕ}, 1 ≤ Q → ∀ (a : ℤ → ℂ) (M : ℤ) (N : ℕ),
    ∑ k ∈ range Q, ((k + 1 : ℕ) : ℝ) / (k + 1).totient *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2

/-- Conductor facts, the induced-value formula, and the precise fiber bijection
needed for reindexing y = r*d, including the totient denominator inequality. -/
def Induced : Prop :=
  (∀ (y : ℕ), 1 ≤ y → ∀ χ : DirichletCharacter ℂ y,
    1 ≤ χ.conductor ∧ χ.conductor ∣ y ∧ χ.primitiveCharacter.IsPrimitive ∧
      (∀ n : ℕ, χ (n : ZMod y) =
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          if Nat.Coprime n (y / χ.conductor) then 1 else 0) ∧
      χ.conductor.totient * (y / χ.conductor).totient ≤ y.totient) ∧
  (∀ (r d : ℕ), 1 ≤ r → 1 ≤ d →
    ∃ e : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r} ≃
          {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
      ∀ χ, ∀ n : ℕ, χ.1 (n : ZMod (r * d)) =
        (e χ).1 (n : ZMod r) * if Nat.Coprime n d then 1 else 0)

/-- Exact separated indicator, universally bounded factors, one logarithm.
The lo > hi case is an empty interval and is handled before invoking this. -/
def Separation : Prop :=
  ∀ (H lo hi : ℕ), 1 ≤ H → 1 ≤ lo → lo ≤ hi →
    ∃ (m : ℕ) (c : Fin m → ℂ) (u v : Fin m → ℕ → ℂ),
      m = 2 * H + 1 ∧
      (∀ j a, ‖u j a‖ ≤ 1) ∧ (∀ j h, ‖v j h‖ ≤ 1) ∧
      (∑ j, ‖c j‖) ≤ 4 * (1 + Real.log ((H : ℝ) + 1)) ∧
      ∀ (a h : ℕ), 1 ≤ a → 1 ≤ h → h ≤ H →
        (if lo ≤ a * h ∧ a * h ≤ hi then (1 : ℂ) else 0) =
          ∑ j, c j * u j a * v j h

/-- All conductors, with the support hypothesis actually needed by character
orthogonality. Q=0, nu=0, arbitrary intervals and coefficients are included. -/
def Orthogonality : Prop :=
  ∀ (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
    (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) →
      TLeft X Q W ν ξ γ lo hi = TMain X Q W ν ξ γ lo hi (Q : ℝ)

/-- One a-block (Y,2Y], one cofactor cutoff H, and one fixed d=y'.
The cutoff of the primitive modulus is exactly floor(2R). -/
def LsDyadic : Prop :=
  ∀ (R : ℝ) (Y H d : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ),
    1 ≤ R → 1 ≤ Y → 1 ≤ d → A ⊆ Ioc Y (2 * Y) →
    (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
      ∑ j ∈ (range ⌊2 * R⌋₊).filter (fun j => R < ((j + 1 : ℕ) : ℝ)),
        (1 / ((j + 1).totient : ℝ)) *
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
              (fun ψ => ψ.IsPrimitive),
            ‖∑ a ∈ A, if Nat.Coprime a d then α a * ψ (a : ZMod (j + 1)) else 0‖ *
            ‖∑ h ∈ Icc 1 H, if Nat.Coprime h d then β h * ψ (h : ZMod (j + 1)) else 0‖ ≤
        R⁻¹ * Real.sqrt (((Y : ℝ) + 2 * (⌊2 * R⌋₊ : ℝ) ^ 2) * Y) *
          Real.sqrt (((H : ℝ) + 2 * (⌊2 * R⌋₊ : ℝ) ^ 2) * H)

/-- The exact finite Holder inequality with exponents 3 and 3/2 used for
the divisor weights. Zero terms and Q=0 are included. -/
def HolderStep : Prop :=
  ∀ (Q k : ℕ) (b : ℕ → ℝ), (∀ y ∈ Icc 1 Q, 0 ≤ b y) →
    ∑ y ∈ Icc 1 Q, (tau k y : ℝ) * b y ≤
      (∑ y ∈ Icc 1 Q, (tau k y : ℝ) ^ (3 : ℕ) * b y) ^ (1 / 3 : ℝ) *
        (∑ y ∈ Icc 1 Q, b y) ^ (2 / 3 : ℝ)

/-- The exact left side of LsBody, with Q made explicit for reductions. -/
def lsMass (X : Data) (Q : ℕ) (R : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ) : ℝ :=
  ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
      ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖

/-- The elementary sum over the cofactor modulus costs exactly one logarithm. -/
def TotientLog : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ,
    ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) ≤
      C * (1 + Real.log ((Q : ℝ) + 1))

/-- The analytic reduction before absorbing x^{o(1)}. LsDyadic supplies
the block estimate; Induced, Separation, and TotientLog supply three logs. -/
def LsReduction : Prop :=
  ∀ (K0 : ℕ) (θ cA : ℝ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA →
    ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (_ : X.K = K0) (f R : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
        Bands X x θ f → 1 ≤ R → R ≤ x ^ (9 / 20 : ℝ) →
        (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ lo → (hi : ℝ) ≤ cA * x →
          lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi ≤
            C * Real.log x ^ (3 : ℝ) *
              (R * Real.sqrt x + Real.sqrt (x * Real.exp ((K0 : ℝ) * Real.log x ^ θ)) +
                x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹)

/-- Deterministic asymptotic absorption; the cap on f is only used when
there is a tuple. If a band is empty, Fb and lsMass are identically zero. -/
def LsAbsorption : Prop :=
  ∀ (K0 : ℕ) (θ : ℝ), 1 ≤ K0 → 0 < θ → θ < 1 →
    ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ f R : ℝ, 1 ≤ f → f ≤ Real.exp (Real.log x ^ θ) →
        1 ≤ R → R ≤ x ^ (9 / 20 : ℝ) →
          R * Real.sqrt x + Real.sqrt (x * Real.exp ((K0 : ℝ) * Real.log x ^ θ)) +
            x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹ ≤
              C * x * (R⁻¹ + f ^ (-(1 / 2 : ℝ)))

/-- A slightly stronger elementary progression estimate. The alternative
coprimality hypothesis is needed for Type I and is absent from ApBody.
The second disjunct gives ApBody verbatim. -/
def ProgressionEstimate : Prop :=
  ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 →
    0 < cA → ν ≠ 0 → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0) (f : ℝ)
        (ξ γ : ℕ → ℂ) (y : ℕ),
        Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
        (Nat.Coprime y ν.natAbs ∨ ∀ i : Fin X.K, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) →
        (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
        1 ≤ y → (y : ℝ) ≤ x ^ (9 / 20 : ℝ) →
          ∑ N ∈ (Icc 1 ⌊cA * x⌋₊).filter
            (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), ‖Fb X ξ γ N‖ ≤ C * x / y

/-- A conductor chunk before applying the weight W. The modulus is j+1. -/
def chunk (X : Data) (R : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi j : ℕ) : ℂ :=
  (1 / (((j + 1).totient : ℝ) : ℂ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
      (starRingEnd ℂ) (χ (ν : ZMod (j + 1))) *
        ∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))

/-- The entire conductor tail, before applying W. -/
def tail (X : Data) (T : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi j : ℕ) : ℂ :=
  (1 / (((j + 1).totient : ℝ) : ℂ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun χ => T < (χ.conductor : ℝ)),
      (starRingEnd ℂ) (χ (ν : ZMod (j + 1))) *
        ∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))

/-- The exact finite identity that connects Orthogonality with the tail bound. -/
def ErrorIdentity : Prop :=
  ∀ (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi : ℕ) (R0 : ℝ), 0 ≤ R0 →
    (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) →
      TLeft X Q W ν ξ γ lo hi - TMain X Q W ν ξ γ lo hi R0 =
        ∑ j ∈ range Q, W (j + 1) * tail X R0 ν ξ γ lo hi j

/-- Cubic divisor moments of one chunk and of a whole tail. D is chosen
after k and before K0; this is essential for the final C2 order.
The tail estimate uses ProgressionEstimate on moduli coprime to nu. -/
def ConductorMoments : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 →
      0 < cA → ν ≠ 0 → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧
        ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0) (f : ℝ)
          (ξ γ : ℕ → ℂ) (lo hi : ℕ),
          Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
          1 ≤ lo → (hi : ℝ) ≤ cA * x →
          (∀ R : ℝ, 1 ≤ R →
            ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
              (tau k (j + 1) : ℝ) ^ (3 : ℕ) * ‖chunk X R ν ξ γ lo hi j‖ ≤
                C * x * R * Real.log x ^ D) ∧
          (∀ T : ℝ, 1 ≤ T →
            ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
              (tau k (j + 1) : ℝ) ^ (3 : ℕ) * ‖tail X T ν ξ γ lo hi j‖ ≤
                C * x * T * Real.log x ^ D)

/-- LsBody summed over conductor doublings above f^(1/10), keeping
absolute values INSIDE the character sum. This also bounds every higher
complex tail despite possible cancellation at the lower cutoff.
It adds at most one log, and needs no Vb bound. -/
def TailFirstMoment : Prop :=
  ∀ (K0 : ℕ) (θ cA : ℝ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA →
    ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (_ : X.K = K0) (f : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
        Bands X x θ f → (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
        1 ≤ lo → (hi : ℝ) ≤ cA * x →
          ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (1 / ((j + 1).totient : ℝ)) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
                (fun χ => f ^ (1 / 10 : ℝ) < (χ.conductor : ℝ)),
              ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ ≤
                C * x * Real.log x ^ (4 : ℝ) * f ^ (-(1 / 10 : ℝ))

/-- Weighted tail bound before W and its factor (log x)^k. This is the
short analytic input for TypeIBody after ErrorIdentity. -/
def WeightedTail : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 →
      0 < cA → ν ≠ 0 → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (f R0 : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
          Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
          1 ≤ R0 → R0 ≤ f ^ (1 / 10 : ℝ) →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
          1 ≤ lo → (hi : ℝ) ≤ cA * x →
            ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
              (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖ ≤
                C * x * Real.log x ^ D * R0 ^ (-(1 / 3 : ℝ))

end
end TypeIPlan

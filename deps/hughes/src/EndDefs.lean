import PairDefs
import PairRH

/-!
# Frozen definitions for Endpoint (the paper lines 889-902, 934-947, 1029-1035)

Imports the frozen `PairDefs` and `PairRH` by name. Only definitions; no proofs.

Here `M` and `N` are the paper's `M` and `N'`; at the dyadic scale `d_0 = 2^j` the box of line 928 is
`[A, 16A] × [N, 2N]` with `A = 2^j Y M`.

* `sig σ n = ∏_{p ∣ n} σ_p` (line 902).
* `fSig` : the endpoint function `f_σ(P,G) = conj σ(∏G) · α_{P_1/∏G} · conj β_{P_2}` of (eq:endpoint). The
 division is integer division; it is exact when the primes of `G` are distinct, since all divide `P_1`.
* `kAt k j` : the kernel data `k` at the scale `d_0 = 2^j`.
* `opSum` : `∑_{j<n} 2^{-j} ⟨f_σ, 𝒦 f_σ⟩_*` at `d_0 = 2^j` (line 1031).
* `Tup X`, `aval` : one prime from each band and its product (the set `A_T` of the paper).
* `wAB a b` : the probability `w(a,b)` of line 1031, written out: in each band, `J` ordered draws with
 probabilities `1/(p V_i)` are distinct and avoid `a_i`, `b_i`.
* `Hnu`, `Dterm`, `Dprim` : `H_ν(t;a,b)` and `𝒟(a,b)` of lines 889-891, with `t = bmk - ars`. `Dprim` is
 the paper's `𝒟(a,b)` with the sums over `1 ≤ m, r ≤ 2M`, `1 ≤ k, s ≤ 2N`, keeping only the terms with
 `gcd(m,s) = gcd(r,k) = 1` (primitive positions, line 947). The full `𝒟(a,b)` is not defined here.
* `pairSum` : `∏_i V_i^{-2} ∑_{(a,b)=1} σ(a) conj σ(b) w(a,b) 𝒟'(a,b)` with `𝒟' = Dprim` (line 1031).
* `KBound` : the operator bound of the top-level audit's `AuditOperator.kbound` (module `AuditOperator` / `AuditMomentAR`).
-/

namespace EngineEnd

open Reg Count Dirty Engine EngineRoot EnginePair

/-- `σ(n) = ∏_{p ∣ n} σ_p` (line 902). -/
noncomputable def sig (σ : ℕ → ℂ) (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, σ p

/-- `∏ G`. -/
noncomputable def prodG (X : Data) (G : Finset (Site X)) : ℕ := ∏ q ∈ G, val (X := X) q

/-- The endpoint function of (eq:endpoint). -/
noncomputable def fSig (X : Data) (A B : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (x : AState X A B) : ℂ :=
  (starRingEnd ℂ) (sig σ (prodG X (grpA x))) * α ((posA x).1 / (prodG X (grpA x) : ℤ)) *
    (starRingEnd ℂ) (β (posA x).2)

/-- The kernel data at the dyadic scale `d_0 = 2^j`. -/
def kAt (k : Kern) (j : ℕ) : Kern := ⟨k.Y, 2 ^ j, k.η, k.ψ1, k.cmp⟩

/-- `∑_{j<n} 2^{-j} ⟨f_σ, 𝒦 f_σ⟩_*` at `d_0 = 2^j` (line 1031). -/
noncomputable def opSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ)
    (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ *
    pairStar X (KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N) (fSig X (2 ^ j * k.Y * M) N σ α β)

/-- One prime from each band. -/
abbrev Tup (X : Data) : Type := (i : Fin X.K) → {p : ℕ // p ∈ P X i}

/-- `a = ∏_i a_i`. -/
def aval {X : Data} (a : Tup X) : ℕ := ∏ i, (a i).1

/-- `w(a,b)` (line 1031). -/
noncomputable def wAB (X : Data) (a b : Tup X) : ℝ :=
  ∏ i : Fin X.K, (Vb X i ^ X.J)⁻¹ * (X.J.factorial : ℝ) *
    ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J, ∏ p ∈ S, (1 : ℝ) / p

/-- `H_ν(t; a, b) = ψ_ν(t/Y) ∫_{M_ν} e(θ(t - ν(a-b))) dθ` (line 889). -/
noncomputable def Hnu (k : Kern) (L A0 : ℝ) (ν t : ℤ) (a b : ℕ) : ℂ :=
  (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) * cmpNu L A0 k.Y ν (t - ν * ((a : ℤ) - b))

/-- One term of `𝒟(a,b)` (line 891), `t = bmk - ars`. -/
noncomputable def Dterm (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (a b : ℕ) (m kk r s : ℤ) : ℂ :=
  α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
    ((if (b : ℤ) * m * kk - a * r * s = ν * ((a : ℤ) - b) then 1 else 0) -
      Hnu k L A0 ν ((b : ℤ) * m * kk - a * r * s) a b)

/-- `𝒟(a,b)` restricted to primitive positions: `gcd(m,s) = gcd(r,k) = 1` (line 947). -/
noncomputable def Dprim (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N : ℝ) (a b : ℕ) : ℂ :=
  ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then Dterm k L A0 ν α β a b m kk r s else 0

/-- `∏_i V_i^{-2} ∑_{(a,b)=1} σ(a) conj σ(b) w(a,b) 𝒟'(a,b)` (line 1031), with `𝒟' = Dprim`. -/
noncomputable def pairSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      if Nat.Coprime (aval a) (aval b) then
        sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * (wAB X a b : ℂ) *
          Dprim k L A0 ν α β M N (aval a) (aval b)
      else 0

/-- The closed operator bound: the exact type of the top-level audit's `AuditOperator.kbound`. -/
def KBound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

/-- The closed statements of earlier stages that the targets may use. The top-level audit discharges them with the
audited proofs (`AuditOperator.kbound`, `AuditPair.n32`). -/
def Inputs : Prop := KBound ∧ EnginePairPlan.RH

end EngineEnd

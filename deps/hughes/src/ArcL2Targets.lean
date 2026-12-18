import ArcL2Defs

/-!
# Target shapes of ArcL2 (the paper lines 1062-1066, 1075-1081). Statements only.

* `MvMaj := MV → MvMajBody`: (eq:mvmaj), lines 1062-1066 ("because the coefficient at `n` is
 `≪ L^C τ(n/s_0) 1_{s_0 ∣ n}/X`"), in the log form that the frozen `ArcsMV.MV` gives: `L^{2C+4}` for the paper's
 `L^{2C+3}`.
* `ArcL2 := ZBody → S2Body → MellinBody → MV → ArcL2Body`: the REDUCED (eq:arcL2), with `P_s(t+u)` in place of
 `B_λ(t)` and uniformly in `u` (line 1075, last sentence), proved at lines 1077-1081 (to "which proves
 (eq:arcL2) on taking `A_s, A'` large"). The exponents of the modulus (`q ≤ L^{Bq}`) and of the range
 (`|t| ≤ X L^{Bt}`, `X = MN`) are free; the paper's are `Bq = A_0 + 1`, `Bt = A_0 + 2`. The passage from
 `B_λ` to `P_s` (lines 1071-1075) and (eq:arcL2) as printed belong to the downstream module.
* `NonVacAL`: every hypothesis of `ArcL2Body` holds, for every `C_♭ ≥ 1` and arbitrarily large `x`, with
 `q ≥ 3`, `s0 ≥ 2`, `χm` non-principal and the integral positive.
-/

namespace ArcsAL

open ArcsMV

/-- (eq:mvmaj), log form. -/
def MvMajBody : Prop :=
  ∀ C cX : ℝ, 0 ≤ C → 0 < cX → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (M N T0 T : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x → 0 ≤ T →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        K * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))

/-- MvMaj: (eq:mvmaj) from the closed mean value theorem. -/
def MvMaj : Prop := MV → MvMajBody

/-- The reduced (eq:arcL2). -/
def ArcL2Body : Prop :=
  ∀ Bq Bt C Ad κ ϑ cX : ℝ, 0 < Bq → 0 < Bt → 0 ≤ C → 0 < Ad → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 →
    0 < cX →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
        (α β : ℤ → ℂ),
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) → (∀ p : ℕ, ‖w p‖ ≤ 1) →
        Adm x κ M α →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)

/-- ArcL2: the reduced (eq:arcL2) from lem:zetasum, the second claim of lem:sparse, lem:mellin and the mean
value theorem, all closed (the first modulo Ford, the third modulo Khale, Ford and IK (5.80)). -/
def ArcL2 : Prop := ArcsZS.ZBody → ArcsZS.S2Body → ArcsMS.MellinBody → MV → ArcL2Body

/-- Non-vacuity of `ArcL2Body`: for every `C_♭ ≥ 1`, arbitrarily large `x`, with `q ≥ 3`, `s0 ≥ 2`, `χm`
non-principal and the integral positive. -/
def NonVacAL : Prop :=
  ∀ Bq Bt C κ ϑ cX Cflat : ℝ, 0 < Bq → 0 < Bt → 0 ≤ C → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 → 0 < cX →
    1 ≤ Cflat → ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
        (α β : ℤ → ℂ),
        3 ≤ q ∧ (q : ℝ) ≤ Real.log x ^ Bq ∧ 2 ≤ s0 ∧ (∀ p ∈ s0.primeFactors, p ∣ q) ∧ χm ≠ 1 ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        Real.log x ^ Cflat ≤ 2 * P ∧ Real.log P ≤ Real.log x ^ ϑ ∧
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) ∧ (∀ p : ℕ, ‖w p‖ ≤ 1) ∧
        Adm x κ M α ∧
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) ∧ (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) ∧
        0 < ∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2

end ArcsAL

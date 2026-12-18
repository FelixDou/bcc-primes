import EndTargets

/-!
# O from Bij (the paper lines 1024-1035), plan test

`theorem EngineEndO566.o_of_bij (hBij : EngineEnd.Bij) : EngineEnd.O`.
Intended gate call: `pg lean <O node> --uses <Bij node> --file O566.lean --module O566 --decl EngineEndO566.o_of_bij`.
Fresh namespace; imports only the frozen `EndTargets` (which imports `EndDefs`).
-/

namespace EngineEndO566

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- `RootHyp` reads only `k.Y`, `k.cmp`, `k.η`, `k.ψ1` (through `BHyp`: `1 ≤ k.Y`, `BFirst ≤ cY k.Y`), never
`k.d0`; so it holds at `kAt k j`. Definitional. -/
theorem rootHyp_kAt {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ θ A0 Cflat cY cθ ηm L : ℝ} {ψ : ℝ → ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern} (j : ℕ)
    (h : RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k) :
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX (kAt k j) := h

/-- `|σ(n)| = 1` when every `|σ_p| = 1` (line 902). -/
theorem norm_sig {σ : ℕ → ℂ} (hσ : ∀ p : ℕ, ‖σ p‖ = 1) (n : ℕ) : ‖sig σ n‖ = 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p _ => hσ p)

/-- `|f_σ| ≤ Sa Sb` on every arithmetic state. -/
theorem fSig_norm_le {X : Data} {A B : ℝ} {σ : ℕ → ℂ} {α β : ℤ → ℂ} {Sa Sb : ℝ}
    (hσ : ∀ p : ℕ, ‖σ p‖ = 1) (hα : ∀ m : ℤ, ‖α m‖ ≤ Sa) (hβ : ∀ s : ℤ, ‖β s‖ ≤ Sb)
    (y : AState X A B) : ‖fSig X A B σ α β y‖ ≤ Sa * Sb := by
  unfold fSig
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sig hσ, one_mul]
  exact mul_le_mul (hα _) (hβ _) (norm_nonneg _) ((norm_nonneg _).trans (hα 0))

/-- The sum over the scales: `∑_{j<n} 2^{-j} · Ck (2^j Y M) N S^2 F = n Ck Y M N S^2 F`, as an
inequality from per-scale bounds. -/
theorem sum_scales {n : ℕ} {Y M N Ck S F : ℝ} (z : ℕ → ℂ)
    (hz : ∀ j < n, ‖z j‖ ≤ Ck * (2 ^ j * Y * M * N) * S ^ 2 * F) :
    ‖∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ * z j‖ ≤ Ck * (n : ℝ) * (Y * M * N) * S ^ 2 * F := by
  calc ‖∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ * z j‖
      ≤ ∑ j ∈ Finset.range n, ‖((2 : ℂ) ^ j)⁻¹ * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, Ck * (Y * M * N) * S ^ 2 * F := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j < n := Finset.mem_range.1 hj
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
        have h2 : (0 : ℝ) < 2 ^ j := by positivity
        calc ((2 : ℝ) ^ j)⁻¹ * ‖z j‖ ≤ ((2 : ℝ) ^ j)⁻¹ * (Ck * (2 ^ j * Y * M * N) * S ^ 2 * F) :=
              mul_le_mul_of_nonneg_left (hz j hjn) (inv_nonneg.2 h2.le)
          _ = Ck * (Y * M * N) * S ^ 2 * F := by field_simp
    _ = Ck * (n : ℝ) * (Y * M * N) * S ^ 2 * F := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- O from Bij: `Bij → Inputs → OBody`. Uses `KBound` at each scale `j < n` with `A = 2^j Y M`
and `EnginePairPlan.RH` (a). -/
theorem o_of_bij (hBij : Bij) : O := by
  rintro ⟨hK, hRH⟩
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψs hψc hψm hψT hψ4 hν hc hκ hθ hθκ hE0 hA0
    hEK hCf hcY hcθ
  obtain ⟨Ck, x0, hCk⟩ := hK ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψs hψc hψm hψT hν hc hκ hθ
    hθκ hE0 hA0 hEK hCf hcY hcθ
  refine ⟨Ck, max x0 3, ?_⟩
  intro x hx X hX k M N Sa Sb σ α β n hRoot hJ hM hYM hN hcap hσ hαs hαb hβs hβb hom
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have h6 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hNpos : 0 < N := lt_of_lt_of_le h6 hN
  have hR := hRoot
  unfold RootHyp BHyp at hR
  obtain ⟨⟨_, _, _, _, hY1, _⟩, _, _, _, _, hηs, hψeq⟩ := hR
  have hYpos : 0 < k.Y := by linarith
  have hlog : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hxpos]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hCfpos : 0 < Cflat := by
    have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
    linarith
  have hsite := (hRH K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k hRoot).1 hc hCfpos hlog
  have hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4 := by
    intro u hu
    by_contra hcon
    refine hu (hηs u ?_)
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (not_le.1 h)
    · exact Or.inr (not_le.1 h)
  have hψ1 : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1 := by
    intro u hu
    rw [hψeq]
    exact hψ4 u hu
  rw [← hBij X k (Real.log x) A0 ν M N σ α β n hν hYpos hM hNpos hsite hη hψ1 hσ hαs hβs hom]
  unfold opSum
  apply sum_scales
  intro j hjn
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2jn : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hjn.le
  have hYMpos : 0 < k.Y * M := mul_pos hYpos hM
  have hA6 : x ^ (1 / 6 : ℝ) ≤ 2 ^ j * k.Y * M := by
    rw [mul_assoc]
    nlinarith
  have hA2 : 2 ^ j * k.Y * M ≤ x ^ (2 : ℝ) := by
    calc (2 : ℝ) ^ j * k.Y * M = 2 ^ j * (k.Y * M) := by ring
      _ ≤ 2 ^ n * (k.Y * M) := mul_le_mul_of_nonneg_right h2jn hYMpos.le
      _ = 2 ^ n * k.Y * M := by ring
      _ ≤ x ^ (2 : ℝ) := hcap
  exact hCk x hx0 X hX (kAt k j) (2 ^ j * k.Y * M) N (Sa * Sb) (fSig X (2 ^ j * k.Y * M) N σ α β)
    (rootHyp_kAt j hRoot) hJ hA6 hN hA2 (fSig_norm_le hσ hαb hβb)

end EngineEndO566

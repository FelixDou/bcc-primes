import MsInvLParts

/-!
# FarRight (n71, the paper line 861) through the gate. unit.

For `Re s > 1`: `L(s, χ) ≠ 0` and `‖L(s, χ)⁻¹‖ ≤ 1 + 1/(Re s - 1)`.

Proof. Mathlib's `LFunction_eq_LSeries` identifies `L(s, χ)` with the Dirichlet series of `χ`, and
`LSeries.mul_mu_eq_one` says its product with the Dirichlet series of `χ μ` is `1`. So `L(s, χ) ≠ 0`
and `L(s, χ)⁻¹ = ∑ χ(n) μ(n) n^{-s}`. Each term has norm at most `n^{-σ}` (`|χ| ≤ 1`, `|μ| ≤ 1`), so
`‖L(s, χ)⁻¹‖ ≤ ∑_{n ≥ 1} n^{-σ}`, and `ZetaAsymptotics.zeta_limit_aux1` with `termTSum σ ≥ 0` gives
`∑_{n ≥ 1} n^{-σ} ≤ 1 + 1/(σ - 1)`.
-/

namespace FarRight740

open ArcsMS ArcsMSCore Complex LSeries
open scoped LSeries.notation ArithmeticFunction.Moebius

/-- `∑_{n ≥ 0} (n + 1)^{-σ} ≤ 1 + 1/(σ - 1)` for real `σ > 1`. -/
lemma zeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) ≤ 1 + 1 / (σ - 1) := by
  have h := ZetaAsymptotics.zeta_limit_aux1 hσ
  have hT : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg (fun n => ZetaAsymptotics.term_nonneg (n + 1) σ)
  have : 0 ≤ σ * ZetaAsymptotics.termTSum σ := mul_nonneg (by linarith) hT
  linarith

/-- `|χ(n) μ(n)| ≤ 1`. -/
lemma norm_coeff_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(↗χ * ↗μ) n‖ ≤ 1 := by
  simp only [Pi.mul_apply, norm_mul]
  have ha : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have hb : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc ‖χ n‖ * ‖((μ n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
        mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Each term of the Dirichlet series of `χ μ` has norm at most `n^{-σ}` (both are `0` at `n = 0`). -/
lemma norm_term_le_rpow {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ‖term (↗χ * ↗μ) s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
  rw [norm_term_eq]
  split_ifs with hn
  · subst hn
    simp [Real.zero_rpow hs.ne']
  · have hpos : 0 < (n : ℝ) ^ s.re :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
    exact div_le_div_of_nonneg_right (norm_coeff_le χ n) hpos.le

/-- **FarRight** (n71). -/
theorem main : ArcsMSInvL.FarRight := by
  intro q _ χ s hs
  have hL : DirichletCharacter.LFunction χ s = L ↗χ s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  have hmul : L ↗χ s * L (↗χ * ↗μ) s = 1 := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne : L ↗χ s ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  refine ⟨hL ▸ hne, ?_⟩
  have hinv : (L ↗χ s)⁻¹ = L (↗χ * ↗μ) s := inv_eq_of_mul_eq_one_right hmul
  rw [hL, hinv]
  have hsum : LSeriesSummable (↗χ * ↗μ) s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hsumN : Summable (fun n : ℕ => ‖term (↗χ * ↗μ) s n‖) := Summable.norm hsum
  have hsumR : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hre0 : s.re ≠ 0 := by linarith
  calc ‖L (↗χ * ↗μ) s‖ = ‖∑' n, term (↗χ * ↗μ) s n‖ := rfl
    _ ≤ ∑' n, ‖term (↗χ * ↗μ) s n‖ := norm_tsum_le_tsum_norm hsumN
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re :=
        hsumN.tsum_le_tsum (norm_term_le_rpow χ s (by linarith)) hsumR
    _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := by
        rw [hsumR.tsum_eq_zero_add]
        simp [Real.zero_rpow hre0]
    _ ≤ 1 + 1 / (s.re - 1) := zeta_real_le hs

end FarRight740

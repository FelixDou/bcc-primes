import MajFoldPlan

namespace ArcPointGate839.Fit
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory

theorem psi_rescale (ψ : ℝ → ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ψ (-u / (ν : ℝ))) ∧
      HasCompactSupport (fun u => ψ (-u / (ν : ℝ))) := by
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun u => -u / (ν : ℝ)
      invFun := fun u => -(ν : ℝ) * u
      left_inv := by intro u; field_simp
      right_inv := by intro u; field_simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  constructor
  · exact hs.comp (contDiff_id.neg.div_const _)
  · exact hc.comp_homeomorph e

theorem twist_bounds (q : ℕ) [NeZero q] (χa χb : DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) :
    (∀ p : ℕ, ‖(starRingEnd ℂ) (ξ p) * χb (p : ZMod q)‖ ≤ 1) ∧
    (∀ p : ℕ, ‖ξ p * χa (p : ZMod q)‖ ≤ 1) := by
  constructor
  · intro p
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hξ p) (χb.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · intro p
    rw [norm_mul]
    exact (mul_le_mul (hξ p) (χa.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem beta_conj (N B : ℝ) (β : ℤ → ℂ)
    (hs : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hb : ∀ n : ℤ, ‖β n‖ ≤ B) :
    (∀ n : ℤ, (starRingEnd ℂ) (β n) ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) ∧
    (∀ n : ℤ, ‖(starRingEnd ℂ) (β n)‖ ≤ B) := by
  exact ⟨fun n hn => hs n (by simpa using hn), fun n => by simpa using hb n⟩

theorem fit_at_psi_rescale (hf : ArcIntFit) (ψ : ℝ → ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (Bd : ℝ) (hBd : 0 < Bd) (j : ℕ) :
    ∃ CF x0 : ℝ, 0 < CF ∧ ∀ x M N lam : ℝ, x0 ≤ x →
      x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → |lam| ≤ Real.log x ^ Bd →
      1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧
      ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
        (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) *
          (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
        Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
        ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
            (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
          (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
              Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
            ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
              F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  exact hf _ (psi_rescale ψ ν hν hs hc).1 (psi_rescale ψ ν hν hs hc).2 Bd hBd j

end ArcPointGate839.Fit

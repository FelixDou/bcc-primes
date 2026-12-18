import PairTargets
import EngineH

/-! The top-level audit's composition of the operator bound, written before Pairing (pair_terms_probe.lean.txt, lines 281-353, unchanged except that the `example` about RootProbe.momentar is dropped). -/

open Reg Count Dirty Engine EngineRoot
open scoped ContDiff

namespace PairProbe
open EnginePair

/-- The operator bound: P, G and E give `⟨f, 𝒦 f⟩_*` for every bounded `f`. -/
theorem kbound (hI : Inputs) (hP : EnginePair.P) (hG : EnginePair.G) (hE : EngineRoot.E)
    (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcs : HasCompactSupport ψ)
    (hψm : ∀ x, |ψ x| ≤ ψm) (hT0 : ∀ x, T0 < |x| → ψ x = 0)
    (hν : ν ≠ 0) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 2 ≤ κ * K0) (hCf : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat)
    (hcY : 0 < cY) (hcθ : 0 < cθ) :
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := by
  have hA0' : (1 : ℝ) ≤ A0 := by linarith
  have hK0r : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
  have hCf' : 30 * κ * (K0 : ℝ) + 1 ≤ Cflat := by nlinarith
  obtain ⟨Cp, x1, hp⟩ := hP hI ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hs hcs hψm hT0 hν hc hκ hθ hθκ
    hE0 hA0 hKE hCf hcY hcθ
  obtain ⟨Ce, x2, he⟩ := hE ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψm T0 ψ hν hc hκ hθ hθκ hA0' hCf' hcY hcθ
    hψm hT0
  refine ⟨max |Cp| (2 * |Ce|), max (max x1 x2) 3, fun x hx X hX k A B S f hH hJ hAl hBl hAu hf => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hAB : 0 ≤ A * B :=
    mul_nonneg (le_trans (Real.rpow_nonneg hx0.le _) hAl) (le_trans (Real.rpow_nonneg hx0.le _) hBl)
  have h1 := hp x hx1 X hX k A B S f hH hJ hAl hBl hAu hf
  have h2 := hG X k (Real.log x) A0 ν A B S f hf
  obtain ⟨h3, h4⟩ := he x hx2 X hX k A B hH hAl hBl
  have hBF : 0 ≤ BFirst K0 hK0 X hX := by unfold BFirst; exact (Real.exp_pos _).le
  have ha0 : 0 ≤ Real.log x ^ (-E0) := Real.rpow_nonneg hl _
  have hb0 : 0 ≤ Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hl _) (Real.rpow_nonneg hBF _)) (Real.rpow_nonneg hx0.le _)
  generalize Real.log x ^ (-E0) = a at *
  generalize Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)) = b at *
  generalize edgeMass X k ν A B (kNuRaw X k ν A B) = e1 at *
  generalize edgeMass X k ν A B (kNuComp X k (Real.log x) A0 ν A B) = e2 at *
  generalize pairStar X (KK X k (Real.log x) A0 ν A B) f = pk at *
  generalize pairStar X (AAnu X k (Real.log x) A0 ν A B) f = pa at *
  have hS : 0 ≤ S ^ 2 := sq_nonneg S
  have hm1 : |Cp| ≤ max |Cp| (2 * |Ce|) := le_max_left _ _
  have hm2 : 2 * |Ce| ≤ max |Cp| (2 * |Ce|) := le_max_right _ _
  generalize max |Cp| (2 * |Ce|) = m at *
  have t1 : ‖pk‖ ≤ ‖pa‖ + ‖pk - pa‖ := by
    have := norm_add_le pa (pk - pa); simpa using this
  have u1 : Cp * (A * B) * S ^ 2 * a ≤ m * (A * B) * S ^ 2 * a := by
    have : Cp ≤ m := le_trans (le_abs_self _) hm1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hAB) hS) ha0
  have u2 : Ce * (A * B) * b ≤ |Ce| * (A * B) * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hAB) hb0
  have u3 : S ^ 2 * (e1 + e2) ≤ m * (A * B) * S ^ 2 * b := by
    have h5 : e1 + e2 ≤ 2 * |Ce| * (A * B) * b := by linarith
    have h6 : 2 * |Ce| * (A * B) * b ≤ m * (A * B) * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 hAB) hb0
    calc S ^ 2 * (e1 + e2) ≤ S ^ 2 * (m * (A * B) * b) := mul_le_mul_of_nonneg_left (le_trans h5 h6) hS
      _ = m * (A * B) * S ^ 2 * b := by ring
  calc ‖pk‖ ≤ ‖pa‖ + ‖pk - pa‖ := t1
    _ ≤ m * (A * B) * S ^ 2 * a + m * (A * B) * S ^ 2 * b := by linarith
    _ = m * (A * B) * S ^ 2 * (a + b) := by ring

end PairProbe

import AuditEndpoint
import AuditHead
import AuditMertensFinal

/-!
Composition of the outside audits: the headline of Headline with no hypothesis left.

* `inputs`: `EngineHead.Inputs` from the audited operator headline (`AuditEndpoint.obody`) and weights (`w`).
* `hbody`: `EngineHead.HBody` (line 1037 of the paper with the standing lower bound `v0 ≤ V_i`).
* `headline`: the same bound with `v0` removed. Under `RootHyp` the bands are the paper's
 `P_i = {e^{w_i} < p ≤ e^{c w_i}}` with `w_i ≥ Cflat log L`, so the audited Mertens lower bound V1 at `c`
 gives `v0 ≤ V_i` once `Cflat log log x ≥ W0`.
-/

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

namespace AuditHeadline

theorem inputs : EngineHead.Inputs := ⟨AuditEndpoint.obody, AuditEndpoint.w⟩

theorem split : EngineHead.Split := AuditHead.n24

theorem hbody : EngineHead.HBody := AuditHead.n26 inputs

theorem headline :
    ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
          Ch * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0 + 3) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) +
              x ^ (-(1 / 4000 : ℝ)))) := by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψ hψc hψm hψT hψ1 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ
  obtain ⟨_, _, hV1⟩ := AuditMertensFinal.v1
  obtain ⟨v0, W0, hv0, hV⟩ := hV1 c hc
  obtain ⟨Ch, x0, h⟩ := hbody ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν
    hc hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := Nat.one_le_cast.mpr hK0
  have hCf0 : 0 < Cflat := by nlinarith
  refine ⟨Ch, max x0 (Real.exp (Real.exp (W0 / Cflat))), ?_⟩
  intro x hx X hX k M N Sa Sb ξ α β hR hJ
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : Real.exp (Real.exp (W0 / Cflat)) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx1
  have hL : Real.exp (W0 / Cflat) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hx1
  have hLpos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hL
  have hLL : W0 / Cflat ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have hW : W0 ≤ Cflat * Real.log (Real.log x) := by
    rw [div_le_iff₀ hCf0] at hLL; linarith
  refine h x hx0 X hX k M N Sa Sb ξ α β hR hJ ?_
  intro i
  obtain ⟨⟨hband, _, hflat, _⟩, _⟩ := hR
  rw [AuditMertensFinal.vb_eq X i c (hband i)]
  exact hV _ (le_trans hW (hflat i))

end AuditHeadline

import R271Data
import DirtyT2

/-! The weighted entries of `M^raw` through (eq:summands) (`Dirty.SummandsF`,
node n37, taken as a hypothesis): a nonzero weighted entry comes from a joined pair of good states
satisfying the lift conditions with a nonzero raw kernel, and it is at most
`ηm² ψm (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏_{i∉I} ν_i(b_i)`. -/

namespace Dirty
namespace R271

open Reg Count

variable (X : Data) (k : Kern) (good : State (setup X) → Prop) (St I : Finset (Fin (setup X).K))

/-- The weighted entry `|M(s,t)| g(s)/g(t)` of the raw matrix (line 777). -/
noncomputable def summ (q q' : Quad (setup X)) : ℝ :=
  ‖MSI (setup X) (AAAof (setup X) good (kRaw X k)) St I q q'‖ * (gw (setup X) q / gw (setup X) q')

variable {X k good St I}

theorem V_nonneg (i : Fin (setup X).K) : 0 ≤ (setup X).V i := by
  show 0 ≤ ∑ p ∈ P X i, (1 : ℝ) / p
  exact Finset.sum_nonneg (fun p _ => by positivity)

theorem colW_eq (B : ℕ) (t : QuadB (setup X) B) :
    colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) t =
      ∑ s : QuadB (setup X) B, summ X k good St I s.1 t.1 := rfl

theorem summ_nonneg (q q' : Quad (setup X)) : 0 ≤ summ X k good St I q q' := by
  unfold summ
  have hg : ∀ q : Quad (setup X), 0 < gw (setup X) q := by
    intro q
    unfold gw
    apply Finset.prod_pos
    intro p _
    apply inv_pos.2
    apply Real.sqrt_pos.2
    exact_mod_cast Fintype.card_pos
  exact mul_nonneg (norm_nonneg _) (div_nonneg (hg q).le (hg q').le)

theorem summ_facts (h37 : SummandsF) {q q' : Quad (setup X)} (h : summ X k good St I q q' ≠ 0) :
    Joined (setup X) q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond (setup X) St I q q' ∧
      kRaw X k q.1.1 q'.1.1 ≠ 0 ∧
      MSI (setup X) (AAAof (setup X) good (kRaw X k)) St I q q' ≠ 0 := by
  have hM : MSI (setup X) (AAAof (setup X) good (kRaw X k)) St I q q' ≠ 0 := by
    intro h0
    apply h
    unfold summ
    rw [h0, norm_zero, zero_mul]
  have e := h37 (setup X) good (kRaw X k) V_nonneg St I q q'
  unfold summ at h
  rw [e] at h
  split_ifs at h with hc
  · refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_, hM⟩
    intro hk
    apply h
    rw [hk, norm_zero]
    ring
  · exact absurd rfl h

theorem summ_le (h37 : SummandsF) (ηm ψm : ℝ) (hη : ∀ x, |k.η x| ≤ ηm)
    (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (q q' : Quad (setup X)) :
    summ X k good St I q q' ≤
      ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ * (∏ i ∈ I, ((setup X).V i)⁻¹) *
        ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => (setup X).band p ∉ I), nu (setup X) p := by
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψm : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hc0 : 0 ≤ ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ := by positivity
  have hcI : 0 ≤ ∏ i ∈ I, ((setup X).V i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.2 (V_nonneg i))
  have hW : 0 ≤ ∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => (setup X).band p ∉ I),
      nu (setup X) p :=
    Finset.prod_nonneg (fun p _ => inv_nonneg.2 (mul_nonneg (V_nonneg _) (Nat.cast_nonneg _)))
  have e := h37 (setup X) good (kRaw X k) V_nonneg St I q q'
  unfold summ
  rw [e]
  split_ifs
  · apply mul_le_mul_of_nonneg_right _ hW
    apply mul_le_mul_of_nonneg_right _ hcI
    apply mul_le_mul_of_nonneg_right _ hc0
    exact kRaw_le k ηm ψm hη hψ _ _
  · have : 0 ≤ ηm ^ 2 * ψm := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg this hc0) hcI) hW

end R271
end Dirty

import T2LiftLem

/-!
Proof of the frozen `Dirty.SummandsBk` (node n10, `DirtyT2.lean`; the paper line 782, mirror).

As for `SummandsF`, with the roles of the two weights exchanged: on the support
`‖MSI‖ = c ‖κ‖ a b` (`msi_norm`), `g(q) b = g(q') a` (`gw_cross`), and since a joined pair has exactly one
site of `G' \ G` in each band (`Joined` is symmetric in the intersection), `c b² = (J+1)^{-K} ∏_{i∈St} V_i⁻¹
∏ ν(a)` (`band_prod` for `(G', G, St)`). Hence `‖MSI‖ g(q') = c ‖κ‖ b (g(q') a) = c b² ‖κ‖ g(q)`, and the
claim follows after dividing by `g(q) > 0`. Off the support both sides vanish.
-/

namespace Dirty
namespace P263

open Reg

open Classical in
theorem summandsBk_holds : SummandsBk := by
  intro D good κ hV St I q q'
  by_cases hA : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1
  · by_cases hL : LiftCond D St I q q'
    · have hc : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q' :=
        ⟨hA.1, hA.2.1, hA.2.2, hL⟩
      rw [ite_eq_left hc, mul_div_assoc', div_eq_iff (gw_pos q).ne',
        msi_norm good κ hV St I q q' hA hL]
      have hx := gw_cross St I q q' hL
      have hJ : ∀ i : Fin D.K,
          ((grp q'.1.1 ∩ grp q.1.1).filter (fun p => D.band p = i)).card = D.J := by
        intro i
        rw [Finset.inter_comm]
        exact hA.1 i
      have hb := band_prod (grp q'.1.1) (grp q.1.1) q'.1.1.2 hJ St
      linear_combination
        (-((∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) * ‖κ q.1.1 q'.1.1‖ *
          (∏ p ∈ (grp q'.1.1 \ grp q.1.1).filter (fun p => D.band p ∉ St),
            (Real.sqrt (n D p : ℝ))⁻¹))) * hx +
        ‖κ q.1.1 q'.1.1‖ * gw D q * hb
    · have hc : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q') :=
        fun h => hL h.2.2.2
      rw [ite_eq_right hc, msi_zero_of_not_lift hL, norm_zero, zero_mul]
  · have hc : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q') :=
      fun h => hA ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right hc, msi_zero_of_not good κ St I q q' hA, norm_zero, zero_mul]

end P263
end Dirty

import T2LiftLem

/-!
Proof of the frozen `Dirty.SummandsF` (node n9, `DirtyT2.lean`; the paper lines 780-782).

Off joined good pairs `AAAof` is zero, and off `LiftCond` some factor of the entry is zero, so both sides
vanish. On the support, with `c = ∏_i (V_i (J+1))⁻¹ ≥ 0` (here `V ≥ 0` is used), `a` the product of
`n_p^{-1/2}` over the sites of `G \ G'` outside `I` and `b` over `G' \ G` outside `St`:
`‖MSI‖ = c ‖κ‖ a b` (`msi_norm`), `g(q) b = g(q') a` (`gw_cross`), and since a joined pair has exactly one
site of `G \ G'` in each band, `c a² = (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏ ν(b)` (`band_prod`). Hence
`‖MSI‖ g(q) = c ‖κ‖ a (g(q) b) = c a² ‖κ‖ g(q')`, which is the claim after dividing by `g(q') > 0`.
-/

namespace Dirty
namespace P263

open Reg

open Classical in
theorem summandsF_holds : SummandsF := by
  intro D good κ hV St I q q'
  by_cases hA : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1
  · by_cases hL : LiftCond D St I q q'
    · have hc : Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q' :=
        ⟨hA.1, hA.2.1, hA.2.2, hL⟩
      rw [ite_eq_left hc, mul_div_assoc', div_eq_iff (gw_pos q').ne',
        msi_norm good κ hV St I q q' hA hL]
      have hx := gw_cross St I q q' hL
      have hb := band_prod (grp q.1.1) (grp q'.1.1) q.1.1.2 hA.1 I
      linear_combination
        (∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹) * ‖κ q.1.1 q'.1.1‖ *
          (∏ p ∈ (grp q.1.1 \ grp q'.1.1).filter (fun p => D.band p ∉ I),
            (Real.sqrt (n D p : ℝ))⁻¹) * hx +
        ‖κ q.1.1 q'.1.1‖ * gw D q' * hb
    · have hc : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q') :=
        fun h => hL h.2.2.2
      rw [ite_eq_right hc, msi_zero_of_not_lift hL, norm_zero, zero_mul]
  · have hc : ¬ (Joined D q.1.1 q'.1.1 ∧ good q.1.1 ∧ good q'.1.1 ∧ LiftCond D St I q q') :=
      fun h => hA ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right hc, msi_zero_of_not good κ St I q q' hA, norm_zero, zero_mul]

end P263
end Dirty

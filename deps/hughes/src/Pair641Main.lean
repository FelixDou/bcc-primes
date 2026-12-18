import Pair641Det
import Pair641Compare

namespace PairBound641

open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

theorem pairBound_of (hTau1 : EngineHeadPlan.Tau1) (hTau2 : Tau2Stmt.Tau2)
    (hHnu : EngineHeadPlan.HnuBound) : EngineHeadPlan.PairBound := by
  intro k L A0 ψm T0 ν M N Sa Sb α β a b hν hL hY hT0 hψ hcut hM hN hνX hYX hsα hα hsβ hβ
    ha0 ha1 hb0 hb1 hga hgb
  have h16 := two_raw_bound hTau1 M N k.Y Sa Sb ν a b α β hν hM hN hνX hY hYX ha0 ha1 hb0 hb1
    hga hgb hα hβ hsα hsβ
  have h24 := weighted_comparison_bound hTau2 hHnu k L A0 ψm T0 ν M N Sa Sb α β a b hν hL hY hT0
    hψ hcut hM hN hνX hα hβ ha0 hb0
  rw [box_cast_sum M N hM.le hN.le]
  calc _ = ∑ q ∈ Bbox M N,
          (wt α β q * ((if Raw ν a b q then (1:ℝ) else 0) + (if Det ν a b q then 1 else 0)) +
            wt α β q * ‖Hnu k L A0 ν (detval a b q) a b‖) := by
        apply Finset.sum_congr rfl
        intro q _
        have hdet : ((b:ℤ) * (q.1.1:ℤ) * (q.1.2:ℤ) - (a:ℤ) * (q.2.1:ℤ) * (q.2.2:ℤ)) =
            detval a b q := by
          simp only [detval, prod1, prod2]; push_cast; ring
        have e1 : (if rawQ ν a b (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ) then (1:ℝ) else 0) =
            (if Raw ν a b q then 1 else 0) := if_congr Iff.rfl rfl rfl
        have e2 : (if Nat.Coprime a b ∧ (b:ℤ) * (q.1.1:ℤ) * (q.1.2:ℤ) - (a:ℤ) * (q.2.1:ℤ) * (q.2.2:ℤ)
              = ν * ((a:ℤ) - b) then (1:ℝ) else 0) = (if Det ν a b q then 1 else 0) :=
          if_congr (by rw [hdet]; rfl) rfl rfl
        rw [e1, e2, hdet]
        simp only [wt]
        ring
    _ = (∑ q ∈ Bbox M N,
          wt α β q * ((if Raw ν a b q then (1:ℝ) else 0) + (if Det ν a b q then 1 else 0))) +
        ∑ q ∈ Bbox M N, wt α β q * ‖Hnu k L A0 ν (detval a b q) a b‖ := Finset.sum_add_distrib
    _ ≤ 120*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3 +
        16*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3 * ψm*(2*T0*|(ν:ℝ)|+1)*L^(3*A0:ℝ) :=
          add_le_add h16 h24
    _ = _ := by ring

end PairBound641

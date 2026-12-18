import Pair641Window
import Pair641Scalar

namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

lemma Hnu_pointwise (hHnu : EngineHeadPlan.HnuBound)
    (k : Kern) (L A0 ψm T0 : ℝ) (ν : ℤ) (a b : ℕ)
    (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 0 < k.Y)
    (hψ : ∀ u, |k.ψ1 u| ≤ ψm)
    (hcut : ∀ u, T0 < |u| → k.ψ1 u = 0) :
    0 ≤ ψm ∧ 0 ≤ L^(3*A0:ℝ) ∧ 0 ≤ ψm*(4*L^(3*A0:ℝ)/k.Y) ∧
    ∀ t : ℤ, ‖Hnu k L A0 ν t a b‖ ≤
      ψm*(4*L^(3*A0:ℝ)/k.Y) *
        (if |(t:ℝ)| ≤ T0 * |(ν:ℝ)| * k.Y then 1 else 0) := by
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hR : 0 ≤ L^(3*A0:ℝ) := Real.rpow_nonneg hL _
  refine ⟨hψ0,hR,by positivity,?_⟩
  intro t
  have h := hHnu k L A0 ψm T0 ν t a b hν hL hY hψ hcut
  split_ifs with ht
  · simpa using h.1
  · rw [h.2 (lt_of_not_ge ht)]
    simp

lemma weighted_comparison_bound
    (hTau2 : Tau2Stmt.Tau2) (hHnu : EngineHeadPlan.HnuBound)
    (k : Kern) (L A0 ψm T0 : ℝ) (ν : ℤ) (M N Sa Sb : ℝ)
    (α β : ℤ → ℂ) (a b : ℕ)
    (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 1 ≤ k.Y) (hT0 : 0 ≤ T0)
    (hψ : ∀ u, |k.ψ1 u| ≤ ψm)
    (hcut : ∀ u, T0 < |u| → k.ψ1 u = 0)
    (hM : 0 < M) (hN : 0 < N) (hνX : |(ν:ℝ)| < M*N)
    (hα : ∀ z, ‖α z‖ ≤ Sa) (hβ : ∀ z, ‖β z‖ ≤ Sb)
    (ha : k.Y ≤ (a:ℝ)) (hb : k.Y ≤ (b:ℝ)) :
    (∑ q ∈ Bbox M N, wt α β q * ‖Hnu k L A0 ν (detval a b q) a b‖) ≤
      16*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3 *
        ψm*(2*T0*|(ν:ℝ)|+1)*L^(3*A0:ℝ) := by
  have hY0 : 0 < k.Y := by linarith
  have hX : 1 < M*N := lt_of_le_of_lt (nu_one ν hν) hνX
  obtain ⟨hψ0,hR0,hC0,hpt⟩ := Hnu_pointwise hHnu k L A0 ψm T0 ν a b hν hL hY0 hψ hcut
  let S : ℝ := (Sa*Sb)^2
  let C : ℝ := ψm*(4*L^(3*A0:ℝ)/k.Y)
  let P : PairPos → Prop := fun q => |(detval a b q:ℝ)| ≤ T0 * |(ν:ℝ)| * k.Y
  have hSC : 0 ≤ S*C := mul_nonneg (sq_nonneg _) hC0
  have hB : (∑ q ∈ Bbox M N, wt α β q * ‖Hnu k L A0 ν (detval a b q) a b‖) ≤
      S*C*((Bbox M N).filter P).card := by
    calc
      _ ≤ ∑ q ∈ Bbox M N, (S*C)*(if P q then 1 else 0) := by
        apply Finset.sum_le_sum
        intro q _
        have h := mul_le_mul (wt_le Sa Sb α β hα hβ q) (hpt (detval a b q))
          (norm_nonneg _) (sq_nonneg _)
        simpa only [S,C,P,mul_assoc] using h
      _ = ∑ q ∈ (Bbox M N).filter P, S*C := by simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]
      _ = _ := by simp [mul_comm]
  have hc := window_count_bound M N k.Y T0 |(ν:ℝ)| a b hM hN hY0 hT0 (abs_nonneg _) ha hb
  have ht := unshifted_square_bound hTau2 (M*N) hX
  have hB0 : 0 ≤ 2*T0*|(ν:ℝ)|+1 := by positivity
  calc
    _ ≤ S*C*((Bbox M N).filter P).card := hB
    _ ≤ S*C*((2*T0*|(ν:ℝ)|+1) * ∑ j ∈ Finset.Icc 1 ⌊4*(M*N)⌋₊, (tau j)^2) :=
      mul_le_mul_of_nonneg_left hc hSC
    _ ≤ S*C*((2*T0*|(ν:ℝ)|+1) * (4*(M*N)*(5+Real.log (M*N))^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hB0) hSC
    _ = _ := by dsimp [S,C]; ring

end PairBound641

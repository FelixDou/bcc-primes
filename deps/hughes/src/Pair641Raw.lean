import Pair641Basic
import Pair641Scalar

namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

lemma raw_quotient (M N Y : ℝ) (ν : ℤ) (a b : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y)
    (ha : Y ≤ (a:ℝ)) (hνX : |(ν:ℝ)| < M*N)
    (q : PairPos) (hq : q ∈ Bbox M N) (hr : Raw ν a b q) :
    ∃ h : ℕ, h ∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊ ∧
      q.1 ∈ RF M N ν a h ∧ q.2 ∈ RF M N ν b h := by
  rcases Finset.mem_product.mp hq with ⟨hqp,hqr⟩
  obtain ⟨j,hj,he1,he2⟩ := hr
  let h := j.toNat
  have hjc : (h:ℤ) = j := Int.toNat_of_nonneg hj.le
  have h1 : 1 ≤ h := by omega
  have he1r : (a:ℝ)*(h:ℝ) = ((q.1.1*q.1.2:ℕ):ℝ)+(ν:ℝ) := by
    have hh : (a:ℤ)*(h:ℤ) = ((q.1.1*q.1.2:ℕ):ℤ)+ν := by
      simpa only [hjc, Nat.cast_mul] using he1.symm
    exact_mod_cast hh
  have hup := (pair_products M N hM hN q.1 hqp).2.2
  have hbound : (h:ℝ) ≤ 5*(M*N)/Y := by
    apply (le_div_iff₀ hY).mpr
    have haH := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg h)
    have hv := le_abs_self (ν:ℝ)
    nlinarith
  refine ⟨h, Finset.mem_Icc.mpr ⟨h1, (Nat.le_floor_iff (by positivity)).mpr hbound⟩, ?_, ?_⟩
  · apply Finset.mem_filter.mpr ⟨hqp, ?_⟩
    simp only [hjc, Nat.cast_mul]
    linear_combination he1
  · apply Finset.mem_filter.mpr ⟨hqr, ?_⟩
    simp only [hjc, Nat.cast_mul]
    linear_combination he2

lemma raw_card_le_divisor_squares (M N Y : ℝ) (ν : ℤ) (a b : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y)
    (ha : Y ≤ (a:ℝ)) (hνX : |(ν:ℝ)| < M*N) :
    (((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      ((∑ h ∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊, tau (((a:ℤ)*(h:ℤ)-ν).toNat)^2) +
       (∑ h ∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊, tau (((b:ℤ)*(h:ℤ)-ν).toNat)^2)) / 2 := by
  let I := Finset.Icc 1 ⌊5*(M*N)/Y⌋₊
  have hs : (Bbox M N).filter (Raw ν a b) ⊆ I.biUnion
      (fun h => (RF M N ν a h).product (RF M N ν b h)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq,hr⟩
    obtain ⟨h,hi,ha,hb⟩ := raw_quotient M N Y ν a b hM hN hY ha hνX q hq hr
    exact Finset.mem_biUnion.mpr ⟨h,hi,Finset.mem_product.mpr ⟨ha,hb⟩⟩
  have hh := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hreal : (((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      ∑ h ∈ I, ((RF M N ν a h).card:ℝ)*((RF M N ν b h).card:ℝ) := by
    simp only [Finset.product_eq_sprod, Finset.card_product] at hh
    exact_mod_cast hh
  apply hreal.trans
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro h _
  have hh := mul_le_mul (RF_le_tau M N ν a h) (RF_le_tau M N ν b h)
    (Nat.cast_nonneg _) (by unfold tau; positivity)
  nlinarith [sq_nonneg (tau (((a:ℤ)*(h:ℤ)-ν).toNat)-tau (((b:ℤ)*(h:ℤ)-ν).toNat))]

lemma raw_card_bound (hTau1 : EngineHeadPlan.Tau1)
    (M N Y : ℝ) (ν : ℤ) (a b : ℕ)
    (hν : ν ≠ 0) (hM : 0 < M) (hN : 0 < N)
    (hνX : |(ν:ℝ)| < M*N) (hY : 1 ≤ Y) (hYX : Y^4 ≤ M*N)
    (ha0 : Y ≤ (a:ℝ)) (ha1 : (a:ℝ) ≤ 4*Y)
    (hb0 : Y ≤ (b:ℝ)) (hb1 : (b:ℝ) ≤ 4*Y)
    (hga : Int.gcd (a:ℤ) ν = 1) (hgb : Int.gcd (b:ℤ) ν = 1) :
    (((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      60*((M*N)/Y)*(5+Real.log (M*N))^3 := by
  have hX : 1 < M*N := lt_of_le_of_lt (nu_one ν hν) hνX
  have ha : 1 ≤ a := by exact_mod_cast (hY.trans ha0)
  have hb : 1 ≤ b := by exact_mod_cast (hY.trans hb0)
  have h1 := shifted_square_bound hTau1 (M*N) Y ν a hX hY hYX hνX ha ha1 hga
  have h2 := shifted_square_bound hTau1 (M*N) Y ν b hX hY hYX hνX hb hb1 hgb
  have h3 := raw_card_le_divisor_squares M N Y ν a b hM hN (by linarith) ha0 hνX
  linarith

lemma weighted_raw_bound (hTau1 : EngineHeadPlan.Tau1)
    (M N Y Sa Sb : ℝ) (ν : ℤ) (a b : ℕ) (α β : ℤ → ℂ)
    (hν : ν ≠ 0) (hM : 0 < M) (hN : 0 < N)
    (hνX : |(ν:ℝ)| < M*N) (hY : 1 ≤ Y) (hYX : Y^4 ≤ M*N)
    (ha0 : Y ≤ (a:ℝ)) (ha1 : (a:ℝ) ≤ 4*Y)
    (hb0 : Y ≤ (b:ℝ)) (hb1 : (b:ℝ) ≤ 4*Y)
    (hga : Int.gcd (a:ℤ) ν = 1) (hgb : Int.gcd (b:ℤ) ν = 1)
    (hα : ∀ z, ‖α z‖ ≤ Sa) (hβ : ∀ z, ‖β z‖ ≤ Sb) :
    (∑ q ∈ Bbox M N, wt α β q * (if Raw ν a b q then 1 else 0)) ≤
      60*(Sa*Sb)^2*((M*N)/Y)*(5+Real.log (M*N))^3 := by
  apply (weighted_indicator_le _ _ _ ((Sa*Sb)^2) (fun q _ => wt_le Sa Sb α β hα hβ q)).trans
  have h := mul_le_mul_of_nonneg_left
    (raw_card_bound hTau1 M N Y ν a b hν hM hN hνX hY hYX ha0 ha1 hb0 hb1 hga hgb)
    (sq_nonneg (Sa*Sb))
  convert h using 1 <;> ring

end PairBound641

import Ls905Growth
import Ls905Block

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1500000

lemma mass_blocks (hI : Induced) (X : Data) (Q : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (ξ γ : ℕ → ℂ) (lo hi m : ℕ) (hlo : 1 ≤ lo)
    (hinj : Function.Injective (av (X := X)))
    (hA : ∀ a ∈ products X, 1 < a ∧ a ≤ 2 ^ m) :
    lsMass X Q R ξ γ lo hi ≤
      ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) *
        ∑ k ∈ range m, mean R (fun r ψ =>
          ‖rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) := by
  apply (mass_induced hI X Q R hR ξ γ lo hi).trans
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ mean R (fun r ψ => ∑ k ∈ range m,
        ‖rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) := by
      apply mean_mono
      intro r ψ
      rw [induced_blocks X hinj m r d lo hi ψ ξ γ hlo hA]
      exact norm_sum_le _ _
    _ = _ := mean_sum _ _ _

lemma uniform_block (hS : Separation) (hD : LsDyadic)
    (K : ℕ) (x θ cA f R : ℝ) (A : Finset ℕ) (ξ γ : ℕ → ℂ)
    (lo hi k d : ℕ) (hx : Real.exp 2 ≤ x) (hc : 0 < cA) (hf : 1 ≤ f)
    (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ f < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp ((K : ℝ) * Real.log x ^ θ))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ cA * x) :
    mean R (fun r ψ => ‖rect (blk A (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) ≤
      36 * max 1 cA * (cA + 2) * Real.log x *
        (R * Real.sqrt x + Real.sqrt (x * Real.exp ((K : ℝ) * Real.log x ^ θ)) +
          x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹) := by
  have hx1 := x_large x hx
  have hxp : 0 < x := by linarith
  have hL := log_large x hx
  have hY : 1 ≤ 2 ^ k := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))
  by_cases he : blk A (2 ^ k) = ∅
  · simp only [he, rect, sum_empty, norm_zero, mean, sum_const_zero, mul_zero]
    positivity
  have hne : (blk A (2 ^ k)).Nonempty := nonempty_iff_ne_empty.mpr he
  obtain ⟨a, ha⟩ := hne
  obtain ⟨haA, hak⟩ := mem_filter.mp ha
  have hprod := hA a haA
  have hYB : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp ((K : ℝ) * Real.log x ^ θ) := by
    have hh : ((2 ^ k : ℕ) : ℝ) < a := by exact_mod_cast hak.1
    exact hh.le.trans hprod.2.2
  have hfY : f < 2 * ((2 ^ k : ℕ) : ℝ) := by
    have hh : (a : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hak.2
    exact hprod.2.1.trans_le hh
  have hYY : ((2 ^ k : ℕ) : ℝ) * (hi / (2 ^ k) : ℕ) ≤ cA * x := by
    have hh : (2 ^ k) * (hi / (2 ^ k)) ≤ hi := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self hi (2 ^ k)
    exact (by exact_mod_cast hh : ((2 ^ k : ℕ) : ℝ) * (hi / (2 ^ k) : ℕ) ≤ hi).trans hhi
  have hHH : ((hi / (2 ^ k) : ℕ) : ℝ) ≤ cA * x :=
    (by exact_mod_cast Nat.div_le_self hi (2 ^ k) : ((hi / (2 ^ k) : ℕ) : ℝ) ≤ hi).trans hhi
  have hlog := log_H x cA hx hc (hi / (2 ^ k)) hHH
  have hb := D_bound x cA f (Real.exp ((K : ℝ) * Real.log x ^ θ)) R (2 ^ k) (hi / (2 ^ k))
    hxp hc hf hR hY hYB hfY hYY
  calc
    _ ≤ 4 * (1 + Real.log (((hi / (2 ^ k) : ℕ) : ℝ) + 1)) * D R (2 ^ k) (hi / (2 ^ k)) :=
      block_bound hS hD R (2 ^ k) (hi / (2 ^ k)) d lo hi (blk A (2 ^ k)) ξ γ hR hY hd
        (fun a ha => mem_Ioc.mpr (mem_filter.mp ha).2) hξ hγ hlo hlh
    _ ≤ 4 * ((cA + 2) * Real.log x) *
        (9 * max 1 cA * (R * Real.sqrt x + Real.sqrt (x * Real.exp ((K : ℝ) * Real.log x ^ θ)) +
          x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) hb
        (D_nonneg (by linarith) _ _) (by positivity)
    _ = _ := by ring

theorem reduction (hI : Induced) (hS : Separation) (hD : LsDyadic)
    (hT : TotientLog) (hP : TypeIPins.Pins) : LsReduction := by
  obtain ⟨Ct, hCtpos, hCt⟩ := hT
  intro K θ cA hK hθ hθ1 hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 108 * max 1 cA * Ct * (cA + 2) * ((K : ℝ) / Real.log 2 + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, Real.exp 2, hC, ?_, ?_⟩
  · have he := Real.add_one_le_exp (2 : ℝ)
    linarith
  intro x hx X hX f R ξ γ lo hi hBands hR hRQ hξ hγ hlo hhi
  have hx1 := x_large x hx
  have hxp : 0 < x := by linarith
  have hL := log_large x hx
  let B : ℝ := Real.exp ((K : ℝ) * Real.log x ^ θ)
  let F : ℝ := R * Real.sqrt x + Real.sqrt (x * B) +
    x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹
  have hRp : 0 < R := by linarith
  have hfp : 0 < f := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hBands.1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  change lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi ≤ C * Real.log x ^ (3 : ℝ) * F
  by_cases hlh : lo ≤ hi
  swap
  · have he : Icc lo hi = ∅ := Icc_eq_empty_of_lt (by omega)
    simp only [lsMass, he, sum_empty, norm_zero, sum_const_zero, mul_zero]
    positivity
  let Q : ℕ := ⌊x ^ (9 / 20 : ℝ)⌋₊
  let m : ℕ := ⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ + 1
  have hm := dyadic_count K x θ hx hθ1
  change B < ((2 ^ m : ℕ) : ℝ) ∧ (m : ℝ) ≤ ((K : ℝ) / Real.log 2 + 1) * Real.log x at hm
  have hprod := product_bounds K X hX hK x θ f hBands
  have hA : ∀ a ∈ products X, 1 < a ∧ a ≤ 2 ^ m := by
    intro a ha
    have hh := hprod a ha
    refine ⟨by omega, ?_⟩
    exact_mod_cast hh.2.2.trans hm.1.le
  have hinj : Function.Injective (av (X := X)) := hP.1.2.2.2.2.2.2.2.1 X x θ f hBands
  let U : ℝ := 36 * max 1 cA * (cA + 2) * Real.log x * F
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hblock (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
      mean R (fun r ψ =>
        ‖rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) ≤ U :=
    uniform_block hS hD K x θ cA f R (products X) ξ γ lo hi k d hx hc hBands.1 hR hd
      hprod hξ hγ hlo hlh hhi
  have htot : (∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ))) ≤ 3 * Ct * Real.log x := by
    calc
      _ = ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) := (shift_sum Q _).symm
      _ ≤ Ct * (1 + Real.log ((Q : ℝ) + 1)) := hCt Q
      _ ≤ Ct * (3 * Real.log x) :=
        mul_le_mul_of_nonneg_left (log_Q x hx Q (Nat.floor_le (by positivity))) hCtpos.le
      _ = _ := by ring
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) *
        ∑ k ∈ range m, mean R (fun r ψ =>
          ‖rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) :=
      mass_blocks hI X Q R hR ξ γ lo hi m hlo hinj hA
    _ ≤ ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) * ∑ k ∈ range m, U := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun k hk => hblock d (mem_Icc.mp hd).1 k)
    _ = (∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ))) * (m : ℝ) * U := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      rw [← sum_mul]
      ring
    _ ≤ (3 * Ct * Real.log x) * (((K : ℝ) / Real.log 2 + 1) * Real.log x) * U := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul htot hm.2 (Nat.cast_nonneg m) (by positivity)) hU
    _ = C * Real.log x ^ (3 : ℝ) * F := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
      dsimp [C, U]
      ring

end
end Ls905

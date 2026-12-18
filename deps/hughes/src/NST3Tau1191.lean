import Cof2T3
import NoShiuPlan

/-! NST3Tau1191: `Cof2T3.T3Tau` from `NoShiuPlan.Moments` (local build only). T3Tau1099.lean (144 lines) of
Cofactor2 with its three uses of T3Moments1099 (fourth_moment, affine_transport, log_nat_nonneg) replaced by
the hypothesis `hM : NoShiuPlan.Moments` and a local copy of log_nat_nonneg; fresh namespace. Uses exactly Moments, so that
T3Moments1099.lean is passed by the Moments node only. -/

set_option maxHeartbeats 2000000
noncomputable section
open Finset Real
namespace NST3Tau1191

theorem log_nat_nonneg (M : ℕ) : 0 ≤ log (M : ℝ) := by
  by_cases hm : M = 0
  · simp [hm]
  exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)

lemma interval_card (Y H : ℝ) (hY : 0 ≤ Y) (hH : 0 ≤ H) :
    ((Ioc ⌊Y⌋₊ ⌊Y + H⌋₊).card : ℝ) ≤ H + 1 := by
  have hfloor : ⌊Y⌋₊ ≤ ⌊Y + H⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.card_Ioc, Nat.cast_sub hfloor]
  have h1 := Nat.floor_le (by linarith : 0 ≤ Y + H)
  have h2 := Nat.lt_floor_add_one Y
  push_cast at h2
  linarith

lemma moment_bound (hMo : NoShiuPlan.Moments) (A Y : ℝ) (hA : 2 ≤ A) (hAY : A ≤ Y)
    (hY : Real.exp 1 ≤ Y) :
    (∑ n ∈ Ioc 0 ⌊A * Y⌋₊, (n.divisors.card : ℝ)^4) ≤
      1073741824 * A * Y * (Real.log Y)^15 := by
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hY
  have hY0 : 0 < Y := by linarith
  have hL : 1 ≤ log Y := by simpa using Real.log_le_log (Real.exp_pos 1) hY
  have hprod : 0 ≤ A * Y := by positivity
  have hM : (⌊A * Y⌋₊ : ℝ) ≤ A * Y := Nat.floor_le hprod
  have hpow : 0 ≤ (1 + log (⌊A * Y⌋₊ : ℕ)) := by have := log_nat_nonneg ⌊A*Y⌋₊; linarith
  have hlog : 1 + log (⌊A * Y⌋₊ : ℕ) ≤ 4 * log Y := by
    by_cases hz : ⌊A * Y⌋₊ = 0
    · simp only [hz, Nat.cast_zero, log_zero, add_zero]
      linarith
    have hM0 : (0:ℝ) < (⌊A * Y⌋₊ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hmY : (⌊A * Y⌋₊ : ℝ) ≤ Y * Y := hM.trans (mul_le_mul_of_nonneg_right hAY hY0.le)
    have h := Real.log_le_log hM0 hmY
    rw [Real.log_mul (ne_of_gt hY0) (ne_of_gt hY0)] at h
    linarith
  calc
    _ ≤ (⌊A * Y⌋₊ : ℝ) * (1 + log (⌊A * Y⌋₊ : ℕ))^15 := hMo.1 _
    _ ≤ (A * Y) * (4 * log Y)^15 :=
      mul_le_mul hM (pow_le_pow_left₀ hpow hlog 15) (by positivity) hprod
    _ = _ := by ring

lemma interval_support (fa : ℕ) (ν : ℤ) (Y H : ℝ) (hfa : 1 ≤ fa)
    (hY : 1 ≤ Y) (hH : 0 ≤ H) (hHY : H ≤ Y) :
    let A : ℝ := 2 * fa + ν.natAbs
    (∀ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, t ∈ Ioc 0 ⌊A*Y⌋₊) ∧
    (∀ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, ((fa : ℤ)*t+ν).toNat ≤ ⌊A*Y⌋₊) := by
  dsimp
  have hY0 : 0 ≤ Y := by linarith
  have hfaR : (1:ℝ) ≤ fa := by exact_mod_cast hfa
  have hAY : 0 ≤ (2 * (fa:ℝ) + ν.natAbs) * Y := by positivity
  have ht : ∀ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (t:ℝ) ≤ 2*Y := by
    intro t ht
    have h := (mem_Ioc.mp ht).2
    have h' : (t:ℝ) ≤ (⌊Y+H⌋₊:ℝ) := by exact_mod_cast h
    exact h'.trans ((Nat.floor_le (by linarith)).trans (by linarith))
  constructor
  · intro t hti
    apply mem_Ioc.mpr
    refine ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hti).1, ?_⟩
    apply Nat.le_floor
    have h := ht t hti
    have hN : (0:ℝ) ≤ ν.natAbs := by positivity
    nlinarith
  · intro t hti
    have hv : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    have hto : ((fa:ℤ)*t+ν).toNat ≤ fa*t+ν.natAbs := by
      apply Int.toNat_le.mpr
      simpa only [Nat.cast_add, Nat.cast_mul] using (add_le_add_right hv ((fa:ℤ)*t))
    apply hto.trans
    apply Nat.le_floor
    push_cast
    have ht' := ht t hti
    have hn : (0:ℝ) ≤ ν.natAbs := by positivity
    have h := mul_le_mul_of_nonneg_left ht' (by positivity : (0:ℝ) ≤ fa)
    have hvY := mul_le_mul_of_nonneg_left hY hn
    nlinarith

lemma tau_square (hMo : NoShiuPlan.Moments) (fa : ℕ) (ν : ℤ) (Y H : ℝ) (hfa : 1 ≤ fa)
    (hY : 1 ≤ Y) (hH : 0 ≤ H) (hHY : H ≤ Y) :
    (∑ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (t.divisors.card:ℝ) *
      ((((fa:ℤ)*t+ν).toNat).divisors.card:ℝ))^2 ≤
    (H+1) * (∑ n ∈ Ioc 0 ⌊(2*(fa:ℝ)+ν.natAbs)*Y⌋₊, (n.divisors.card:ℝ)^4) := by
  let I := Ioc ⌊Y⌋₊ ⌊Y+H⌋₊
  let M := ⌊(2*(fa:ℝ)+ν.natAbs)*Y⌋₊
  let a : ℕ → ℝ := fun t => t.divisors.card
  let b : ℕ → ℝ := fun t => (((fa:ℤ)*t+ν).toNat).divisors.card
  have hsup := interval_support fa ν Y H hfa hY hH hHY
  have hP : (∑ t ∈ I, a t ^ 4) ≤ ∑ n ∈ Ioc 0 M, (n.divisors.card:ℝ)^4 :=
    sum_le_sum_of_subset_of_nonneg hsup.1 (fun n _ _ => by positivity)
  have hR : (∑ t ∈ I, b t ^ 4) ≤ ∑ n ∈ Ioc 0 M, (n.divisors.card:ℝ)^4 := by
    have h := hMo.2 I fa ν M hfa (fun n => (n.divisors.card:ℝ)^4)
      (by simp) (by intro n; positivity) hsup.2
    have hset : Icc 1 M = Ioc 0 M := by ext n; simp; omega
    simpa only [b, hset] using h
  have hQ : (∑ t ∈ I, (a t*b t)^2) ≤ ∑ n ∈ Ioc 0 M, (n.divisors.card:ℝ)^4 := by
    have hpoint : 2*(∑ t ∈ I, (a t*b t)^2) ≤
        (∑ t ∈ I, a t^4) + (∑ t ∈ I, b t^4) := by
      rw [Finset.mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro t _
      nlinarith [sq_nonneg (a t ^ 2 - b t ^ 2)]
    linarith
  have hCS := sq_sum_le_card_mul_sum_sq (s := I) (f := fun t => a t * b t)
  have hc := interval_card Y H (by linarith) hH
  have hnQ : 0 ≤ ∑ t ∈ I, (a t * b t)^2 := sum_nonneg (fun t _ => sq_nonneg _)
  exact hCS.trans ((mul_le_mul_of_nonneg_right hc hnQ).trans
    (mul_le_mul_of_nonneg_left hQ (by linarith)))

theorem tau_of (hMo : NoShiuPlan.Moments) : Cof2T3.T3Tau := by
  intro fa ν hfa
  let A : ℝ := 2*fa+ν.natAbs
  have hA : 2 ≤ A := by
    dsimp [A]
    have h : (1:ℝ) ≤ fa := by exact_mod_cast hfa
    have hv : (0:ℝ) ≤ ν.natAbs := by positivity
    linarith
  refine ⟨32768 * sqrt A, max (exp 1) A, ?_⟩
  intro Y H hY hH hHY
  have hAY : A ≤ Y := (le_max_right _ _).trans hY
  have hYe : exp 1 ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hYe
  have hL : 0 < log Y := by
    have h : 1 ≤ log Y := by simpa using Real.log_le_log (exp_pos 1) hYe
    linarith
  have hSq := (tau_square hMo fa ν Y H hfa hY1 hH hHY).trans
    (mul_le_mul_of_nonneg_left (moment_bound hMo A Y hA hAY hYe) (by linarith : 0 ≤ H+1))
  have hp : (log Y ^ (15/2:ℝ))^2 = (log Y)^15 := by
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  have hsqrt : (sqrt A)^2 = A := sq_sqrt (by linarith)
  have hroot : (sqrt ((H+1)*Y))^2 = (H+1)*Y := sq_sqrt (by positivity)
  have hnonneg : 0 ≤ 32768 * sqrt A * sqrt ((H+1)*Y) * log Y^(15/2:ℝ) := by positivity
  have hident : (32768 * sqrt A * sqrt ((H+1)*Y) * log Y^(15/2:ℝ))^2 =
      (H+1) * (1073741824 * A * Y * (log Y)^15) := by
    simp only [mul_pow, hsqrt, hroot, hp]
    ring
  rw [← hident] at hSq
  have hnS : 0 ≤ ∑ t ∈ Ioc ⌊Y⌋₊ ⌊Y+H⌋₊, (t.divisors.card:ℝ) *
      ((((fa:ℤ)*t+ν).toNat).divisors.card:ℝ) :=
    sum_nonneg (fun t _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact (sq_le_sq₀ hnS hnonneg).mp hSq

end NST3Tau1191

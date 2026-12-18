import CofPlan
import RoughAlgebra958

noncomputable section
namespace RoughIdentity958
open CofPlan Finset ArithmeticFunction

def trunc (U : ℝ) : ArithmeticFunction ℝ :=
  ⟨muLe U, by simp [muLe, mu]⟩

def mob : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

theorem conv_eval (f g : ArithmeticFunction ℝ) (n : ℕ) :
    conv f g n = (f * g) n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
  rfl

theorem trunc_apply (U : ℝ) (n : ℕ) : trunc U n = muLe U n := rfl
theorem mob_apply (n : ℕ) : mob n = mu n := rfl

theorem gt_apply (U : ℝ) (n : ℕ) : (mob - trunc U) n = muGt U n := by
  change mu n - muLe U n = muGt U n
  by_cases h : (n : ℝ) ≤ U
  · simp [muLe, muGt, h, not_lt.mpr h]
  · simp [muLe, muGt, h, lt_of_not_ge h]

theorem e_apply (U : ℝ) (n : ℕ) :
    (1 - trunc U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = eU U n := by
  change (1 : ArithmeticFunction ℝ) n -
    (trunc U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = eU U n
  simp only [ArithmeticFunction.one_apply,
    ArithmeticFunction.coe_mul_zeta_apply, trunc_apply, eU]

theorem square_sum (U : ℝ) (n : ℕ) :
    conv (conv (muLe U) (muLe U)) (fun _ => 1) n =
      ((trunc U * trunc U) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [conv, mul_one]
  apply sum_congr rfl
  intro d _
  exact conv_eval (trunc U) (trunc U) d

theorem unweighted (U : ℝ) (n : ℕ) :
    mu n = 2 * muLe U n - conv (conv (muLe U) (muLe U)) (fun _ => 1) n +
      conv (muGt U) (eU U) n := by
  have h := RoughAlgebra958.identity mob (trunc U)
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  have hn := congrArg (fun f : ArithmeticFunction ℝ => f n) h
  change mob n = trunc U n + trunc U n -
    ((trunc U * trunc U) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
    ((mob - trunc U) * (1 - trunc U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n at hn
  rw [mob_apply, trunc_apply, ← square_sum] at hn
  have hlast : ((mob - trunc U) *
      (1 - trunc U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n =
      conv (muGt U) (eU U) n := by
    rw [← conv_eval]
    congr 1
    · exact funext (gt_apply U)
    · exact funext (e_apply U)
  rw [hlast] at hn
  linarith

theorem rz_mul (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ArcsMS.RZ Z (a * b) = ArcsMS.RZ Z a * ArcsMS.RZ Z b := by
  simp only [ArcsMS.RZ, Nat.primeFactors_mul ha hb, Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem conv_twist (f g : ℕ → ℝ) (Z : ℝ) (n : ℕ) :
    conv (fun d => f d * ArcsMS.RZ Z d) (fun k => g k * ArcsMS.RZ Z k) n =
      conv f g n * ArcsMS.RZ Z n := by
  unfold conv
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro d hd
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hq0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hd0
  have hR := rz_mul Z d (n / d) hd0.ne' hq0.ne'
  rw [Nat.mul_div_cancel' hdn] at hR
  calc
    f d * ArcsMS.RZ Z d * (g (n / d) * ArcsMS.RZ Z (n / d)) =
      (f d * g (n / d)) * (ArcsMS.RZ Z d * ArcsMS.RZ Z (n / d)) := by ring
    _ = (f d * g (n / d)) * ArcsMS.RZ Z n := by rw [← hR]

theorem weighted (U Z : ℝ) (n : ℕ) :
    mu n * ArcsMS.RZ Z n =
      2 * (muLe U n * ArcsMS.RZ Z n) -
        conv (conv (fun d => muLe U d * ArcsMS.RZ Z d)
          (fun d => muLe U d * ArcsMS.RZ Z d)) (ArcsMS.RZ Z) n +
        conv (fun d => muGt U d * ArcsMS.RZ Z d) (fun k => eU U k * ArcsMS.RZ Z k) n := by
  have hsq : conv (conv (fun d => muLe U d * ArcsMS.RZ Z d)
      (fun d => muLe U d * ArcsMS.RZ Z d)) (ArcsMS.RZ Z) n =
      conv (conv (muLe U) (muLe U)) (fun _ => 1) n * ArcsMS.RZ Z n := by
    have hf := funext (conv_twist (muLe U) (muLe U) Z)
    rw [hf]
    simpa only [one_mul] using conv_twist (conv (muLe U) (muLe U)) (fun _ => 1) Z n
  rw [hsq, conv_twist]
  have h := unweighted U n
  linear_combination ArcsMS.RZ Z n * h

theorem sum_mu (n : ℕ) : (∑ d ∈ n.divisors, mu d) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply, mu] using h

theorem e_vanish (U : ℝ) (k : ℕ) (hk : 1 ≤ k) (hkU : (k : ℝ) ≤ U) : eU U k = 0 := by
  have hsum : (∑ d ∈ k.divisors, muLe U d) = ∑ d ∈ k.divisors, mu d := by
    apply sum_congr rfl
    intro d hd
    have hdU : (d : ℝ) ≤ U :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1)).trans hkU
    simp [muLe, hdU]
  unfold eU
  rw [hsum, sum_mu, sub_self]

theorem e_bound (U : ℝ) (k : ℕ) (hk : 1 ≤ k) : |eU U k| ≤ (k.divisors.card : ℝ) := by
  by_cases hk1 : k = 1
  · subst k
    by_cases hU : (1 : ℝ) ≤ U
    · norm_num [eU, muLe, mu, hU]
    · norm_num [eU, muLe, mu, hU]
  · rw [eU, if_neg hk1, zero_sub, abs_neg]
    calc
      |∑ d ∈ k.divisors, muLe U d| ≤ ∑ d ∈ k.divisors, |muLe U d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ k.divisors, (1 : ℝ) := by
        apply sum_le_sum
        intro d _
        by_cases hd : (d : ℝ) ≤ U
        · simp only [muLe, if_pos hd, mu]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        · simp [muLe, hd]
      _ = (k.divisors.card : ℝ) := by simp

theorem roughIdentity : CofPlan.RoughIdentity := ⟨weighted, e_vanish, e_bound⟩

end RoughIdentity958

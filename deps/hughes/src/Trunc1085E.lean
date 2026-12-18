import Trunc1085D

/-!
# unit, part E: the per-`n` coefficients of the model and of `T1 - T2`.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem gS_nonneg (Z E : ℝ) (k : ℕ) : 0 ≤ gS Z E k := by unfold gS; positivity

open Classical in
/-- The model coefficient: `|Λ_w(n) - 1_{(n,M0)=1} ∑_{y ∣ n} Wmod(y)| ≤ c(w) g(n)`. -/
theorem coef_mod_le (x : ℝ) {fa : ℕ} {ν : ℤ} (hfa : 1 ≤ fa) (hν : ν ≠ 0) {w Z : ℝ}
    (hMw : ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ w) (hwZ : w ≤ Z) (n : ℕ) (hn : n ≠ 0) :
    |Cof2.Lw w n - (if Nat.Coprime n (Cof2Plan.M0 fa ν) then
        (1 : ℝ) * ∑ y ∈ n.divisors, Cof2Plan.Wmod x fa ν w y else 0)|
      ≤ Rough.cZ w * gS Z (x ^ (1 / 100 : ℝ)) n := by
  have hcZ := cZ_nonneg w
  by_cases hc : Nat.Coprime n (Cof2Plan.M0 fa ν)
  · rw [if_pos hc, conj_i fa ν w n hc]
    simp only [Cof2Plan.Wmod, one_mul]
    rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hcZ]
    apply mul_le_mul_of_nonneg_left _ hcZ
    have : ∀ e ∈ n.divisors, (if Cof2Plan.Pfr fa ν w e then Cof2Plan.mu e else 0) -
        Cof2Plan.muE x fa ν w e =
        (if Cof2Plan.Pfr fa ν w e ∧ ¬ (e : ℝ) ≤ x ^ (1 / 100 : ℝ) then Cof2Plan.mu e else 0) := by
      intro e _
      unfold Cof2Plan.muE
      by_cases h1 : Cof2Plan.Pfr fa ν w e
      · by_cases h2 : (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
        · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (fun h => h.2 h2)]; ring
        · rw [if_pos h1, if_neg (fun h => h2 h.2), if_pos ⟨h1, h2⟩]; ring
      · rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]; ring
    rw [Finset.sum_congr rfl this]
    exact tail_le hwZ n
  · rw [if_neg hc, conj_ii fa ν w n hfa hν (Nat.one_le_iff_ne_zero.2 hn) hc hMw, sub_zero, abs_zero]
    exact mul_nonneg hcZ (gS_nonneg _ _ _)

section T12

variable (x κ : ℝ) (fa : ℕ) (ν : ℤ)

/-- `α(d) = μ(d) R_Z(d) 1_{d ≤ U}`. -/
noncomputable def αf : ArithmeticFunction ℝ :=
  ⟨fun d => if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0,
    by simp [Cof2Plan.mu]⟩

/-- `α(d) log d`. -/
noncomputable def αLf : ArithmeticFunction ℝ :=
  ⟨fun d => if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d * Real.log (d : ℝ) else 0, by simp [Cof2Plan.mu]⟩

/-- `λ(l) = Λ(l) R_Z(l) 1_{l ≤ U}`. -/
noncomputable def lamf : ArithmeticFunction ℝ :=
  ⟨fun l => if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l else 0, by simp⟩

/-- `β(e) = μ_E(e)` at `w = Z`. -/
noncomputable def βf : ArithmeticFunction ℝ :=
  ⟨fun e => Cof2Plan.muE x fa ν (Rough.Zc x κ) e, by
    unfold Cof2Plan.muE; split_ifs <;> simp [Cof2Plan.mu]⟩

theorem αf_apply (d : ℕ) : αf x κ d =
    if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0 := rfl
theorem αLf_apply (d : ℕ) : αLf x κ d = αf x κ d * Real.log (d : ℝ) := by
  show (if (d : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d * Real.log (d : ℝ) else 0) = _
  rw [αf_apply]; split_ifs <;> simp
theorem lamf_apply (l : ℕ) : lamf x κ l = if (l : ℝ) ≤ x ^ (1 / 5 : ℝ) then
      ArithmeticFunction.vonMangoldt l * ArcsMS.RZ (Rough.Zc x κ) l else 0 := rfl
theorem βf_apply (e : ℕ) : βf x κ fa ν e = Cof2Plan.muE x fa ν (Rough.Zc x κ) e := rfl

theorem conv_apply (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => f a * g b)]

theorem W1a_conv (y : ℕ) : Cof2Plan.W1a x κ fa ν y = (αf x κ * βf x κ fa ν) y := by
  rw [conv_apply]; rfl

theorem W1_conv (y : ℕ) : Cof2Plan.W1 x κ fa ν y = -(αLf x κ * βf x κ fa ν) y := by
  rw [conv_apply]; rfl

theorem W2_conv (y : ℕ) :
    Cof2Plan.W2 x κ fa ν y = (αf x κ * (lamf x κ * βf x κ fa ν)) y := by
  rw [conv_apply]
  unfold Cof2Plan.W2
  apply Finset.sum_congr rfl
  intro d _
  rw [conv_apply]
  rfl

/-- `∑_{y ∣ n} (f * g)(y) = ∑_{d ∣ n} f(d) (g * ζ)(n/d)`. -/
theorem sum_divisors_conv (f g : ArithmeticFunction ℝ) (n : ℕ) :
    ∑ y ∈ n.divisors, (f * g) y =
      ∑ d ∈ n.divisors, f d * (g * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d) := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, mul_assoc, conv_apply]

open Classical in
/-- The tail at `w = Z`. -/
noncomputable def Tz (k : ℕ) : ℝ :=
  ∑ e ∈ k.divisors, (if Cof2Plan.Pfr fa ν (Rough.Zc x κ) e ∧ ¬ (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
    then Cof2Plan.mu e else 0)

open Classical in
/-- `R_Z(k) = (β * ζ)(k) + T(k)` for `(k, M0) = 1`. -/
theorem RZ_split (k : ℕ) (hk : Nat.Coprime k (Cof2Plan.M0 fa ν)) :
    ArcsMS.RZ (Rough.Zc x κ) k =
      (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k + Tz x κ fa ν k := by
  rw [RZ_eq_sum fa ν _ k hk, ArithmeticFunction.coe_mul_zeta_apply, Tz, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [βf_apply]
  unfold Cof2Plan.muE
  by_cases h1 : Cof2Plan.Pfr fa ν (Rough.Zc x κ) e
  · by_cases h2 : (e : ℝ) ≤ x ^ (1 / 100 : ℝ)
    · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (fun h => h.2 h2)]; ring
    · rw [if_pos h1, if_neg (fun h => h2 h.2), if_pos ⟨h1, h2⟩]; ring
  · rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]; ring

end T12

end Trunc1085

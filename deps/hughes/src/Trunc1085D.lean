import Trunc1085A
import Trunc1085C

/-!
# unit, part D: `TI` as one sum over `n`, supports of the weights, the model coefficient.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

/-- Exchange of the two sums of `TI`, for a weight supported on `y ≤ Q`. -/
theorem sum_swap_aux (I : Finset ℕ) (Q M : ℕ) (lam W : ℕ → ℝ) (G : ℕ → ℂ)
    (hI : ∀ n ∈ I, n ≠ 0) (hW : ∀ y : ℕ, W y ≠ 0 → y ≤ Q) :
    ∑ y ∈ Icc 1 Q, ((W y : ℝ) : ℂ) *
        ∑ n ∈ I.filter (fun n => y ∣ n ∧ Nat.Coprime n M), ((lam n : ℝ) : ℂ) * G n =
      ∑ n ∈ I, (((if Nat.Coprime n M then lam n * ∑ y ∈ n.divisors, W y else 0 : ℝ)) : ℂ) * G n := by
  conv_lhs => simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 := hI n hn
  by_cases hc : Nat.Coprime n M
  · have hsub : ∑ y ∈ Icc 1 Q, (if y ∣ n then (W y : ℝ) else 0) = ∑ y ∈ n.divisors, W y := by
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro y hy; rw [mem_filter] at hy; exact Nat.mem_divisors.2 ⟨hy.2, hn0⟩
      · intro y hy hy'
        by_contra hne
        apply hy'
        rw [mem_filter, mem_Icc]
        exact ⟨⟨Nat.pos_of_mem_divisors hy, hW y hne⟩, Nat.dvd_of_mem_divisors hy⟩
    rw [if_pos hc, ← hsub, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∣ n
    · rw [if_pos ⟨hy, hc⟩, if_pos hy]; ring
    · rw [if_neg (fun h => hy h.1), if_neg hy]; simp
  · rw [if_neg hc]
    simp only [Complex.ofReal_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (fun h => hc h.2), mul_zero]

/-- `TI` as one sum over `n`. -/
theorem TI_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ)
    (hW : ∀ y : ℕ, W y ≠ 0 → (y : ℝ) ≤ x ^ (9 / 20 : ℝ)) :
    Cof2Plan.TI X ξ γ fa ν x lam W =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (((if Nat.Coprime n (Cof2Plan.M0 fa ν) then
        lam n * ∑ y ∈ n.divisors, W y else 0 : ℝ)) : ℂ) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
  unfold Cof2Plan.TI
  exact sum_swap_aux _ _ _ lam W (fun n => TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat))
    (fun n hn => by have := (mem_Ioc.1 hn).1; omega)
    (fun y hy => Nat.le_floor (hW y hy))

theorem rpow_mono_x {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

open Classical in
theorem muE_ne_zero {x : ℝ} {fa : ℕ} {ν : ℤ} {w : ℝ} {e : ℕ} (h : Cof2Plan.muE x fa ν w e ≠ 0) :
    Cof2Plan.Pfr fa ν w e ∧ (e : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
  unfold Cof2Plan.muE at h
  by_contra hc
  exact h (if_neg hc)

theorem Wmod_supp {x : ℝ} (hx : 1 ≤ x) (fa : ℕ) (ν : ℤ) (w : ℝ) (y : ℕ)
    (h : Cof2Plan.Wmod x fa ν w y ≠ 0) : (y : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
  unfold Cof2Plan.Wmod at h
  have h2 : Cof2Plan.muE x fa ν w y ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
  exact (muE_ne_zero h2).2.trans (rpow_mono_x hx (by norm_num))

theorem W1a_supp {x : ℝ} (hx : 1 ≤ x) (κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ)
    (h : Cof2Plan.W1a x κ fa ν y ≠ 0) : (y : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
  unfold Cof2Plan.W1a at h
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hd1 : (d : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_contra hc; apply hne; rw [if_neg hc, zero_mul]
  have he : Cof2Plan.muE x fa ν (Rough.Zc x κ) (y / d) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have he1 := (muE_ne_zero he).2
  have hy : (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hx0 : 0 < x := by linarith
  calc (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := hy
    _ ≤ x ^ (1 / 5 : ℝ) * x ^ (1 / 100 : ℝ) := mul_le_mul hd1 he1 (Nat.cast_nonneg _) (by positivity)
    _ = x ^ (21 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    _ ≤ x ^ (9 / 20 : ℝ) := rpow_mono_x hx (by norm_num)

theorem W1_supp {x : ℝ} (hx : 1 ≤ x) (κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ)
    (h : Cof2Plan.W1 x κ fa ν y ≠ 0) : (y : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
  unfold Cof2Plan.W1 at h
  have h' := neg_ne_zero.1 h
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  have hd1 : (d : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_contra hc; apply hne; rw [if_neg hc, zero_mul]
  have he : Cof2Plan.muE x fa ν (Rough.Zc x κ) (y / d) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have he1 := (muE_ne_zero he).2
  have hy : (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hx0 : 0 < x := by linarith
  calc (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := hy
    _ ≤ x ^ (1 / 5 : ℝ) * x ^ (1 / 100 : ℝ) := mul_le_mul hd1 he1 (Nat.cast_nonneg _) (by positivity)
    _ = x ^ (21 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    _ ≤ x ^ (9 / 20 : ℝ) := rpow_mono_x hx (by norm_num)

theorem W2_supp {x : ℝ} (hx : 1 ≤ x) (κ : ℝ) (fa : ℕ) (ν : ℤ) (y : ℕ)
    (h : Cof2Plan.W2 x κ fa ν y ≠ 0) : (y : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
  unfold Cof2Plan.W2 at h
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hd1 : (d : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_contra hc; apply hne; rw [if_neg hc, zero_mul]
  have hne2 := right_ne_zero_of_mul hne
  obtain ⟨l, hl, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
  have hl1 : (l : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_contra hc; apply hne3; rw [if_neg hc, zero_mul]
  have he : Cof2Plan.muE x fa ν (Rough.Zc x κ) (y / d / l) ≠ 0 :=
    fun h0 => hne3 (by rw [h0, mul_zero])
  have he1 := (muE_ne_zero he).2
  have hy : (y : ℝ) = (d : ℝ) * ((l : ℝ) * ((y / d / l : ℕ) : ℝ)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hl),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hx0 : 0 < x := by linarith
  calc (y : ℝ) = (d : ℝ) * ((l : ℝ) * ((y / d / l : ℕ) : ℝ)) := hy
    _ ≤ x ^ (1 / 5 : ℝ) * (x ^ (1 / 5 : ℝ) * x ^ (1 / 100 : ℝ)) :=
        mul_le_mul hd1 (mul_le_mul hl1 he1 (Nat.cast_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = x ^ (41 / 100 : ℝ) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
    _ ≤ x ^ (9 / 20 : ℝ) := rpow_mono_x hx (by norm_num)

/-- `g(k) = #{e ∣ k : e squarefree, Z-smooth, e > E}`. -/
noncomputable def gS (Z E : ℝ) (k : ℕ) : ℝ :=
  open Classical in (((k.divisors.filter (InS Z E)).card : ℕ) : ℝ)

theorem abs_mu_le (e : ℕ) : |Cof2Plan.mu e| ≤ 1 := by
  unfold Cof2Plan.mu
  rcases ArithmeticFunction.moebius_eq_or e with h | h | h <;> rw [h] <;> norm_num

open Classical in
/-- The tail `∑_{e ∣ k, e ∣ P_𝔯(w), e > E} μ(e)` is at most `g(k)`, for `w ≤ Z`. -/
theorem tail_le {fa : ℕ} {ν : ℤ} {w Z E : ℝ} (hwZ : w ≤ Z) (k : ℕ) :
    |∑ e ∈ k.divisors, (if Cof2Plan.Pfr fa ν w e ∧ ¬ (e : ℝ) ≤ E then Cof2Plan.mu e else 0)|
      ≤ gS Z E k := by
  unfold gS
  rw [Finset.natCast_card_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  by_cases h : Cof2Plan.Pfr fa ν w e ∧ ¬ (e : ℝ) ≤ E
  · rw [if_pos h, if_pos ⟨h.1.1, fun p hp => (h.1.2.2 p hp).trans hwZ, lt_of_not_ge h.2⟩]
    exact abs_mu_le e
  · rw [if_neg h, abs_zero]
    split_ifs <;> norm_num

end Trunc1085

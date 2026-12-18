import Cof2VrB

/-!
# W2D1109: `Cof2VrB.W2Defect` from `Cof2VrB.InvTotient` (Cofactor2)

`J_N = D_N H_N + Δ_N`, `H_N = ∑_{ℓ} Λ(ℓ) R_Z(ℓ)/φ(ℓ) ≤ e L²` (InvTotient at `H = U`), and
`Δ_N = ∑_{d,ℓ} μ(d) R_Z(d) Λ(ℓ) R_Z(ℓ) (1/φ(dℓ) - 1/(φ(d)φ(ℓ)))`. For `ℓ = p^k` (`p > Z`) the bracket is `0` if
`p ∤ d` and `-1/(p φ(d) φ(ℓ))` if `p ∣ d` (`Nat.totient_gcd_mul_totient_mul`); the multiples of `p` cost
`(1/(p-1)) ∑_{m ≤ U} 1/φ(m)`; reindexing `ℓ = p^k` by `(p, k)`, the geometric sum in `k` and the telescoping sum
over `p > Z` give `|Δ_N| ≤ e(1 + L/5) · 8 (L/5) / Z²`.
-/

namespace W2D1109

open Finset Cof2Plan

/-- For `ℓ = p^k`: `|1/φ(d p^k) - 1/(φ(d) φ(p^k))| ≤ [p ∣ d] / (p φ(d) φ(p^k))`. -/
theorem delta_le (p k d : ℕ) (hp : p.Prime) (hk : 0 < k) (hd : 0 < d) :
    |(1 : ℝ) / ((d * p ^ k).totient : ℝ) - 1 / ((d.totient : ℝ) * ((p ^ k).totient : ℝ))| ≤
      if p ∣ d then 1 / ((p : ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ)) else 0 := by
  have hφd : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd
  have hφl : (0:ℝ) < (p ^ k).totient := by exact_mod_cast Nat.totient_pos.2 (pow_pos hp.pos k)
  have hφT : (0:ℝ) < (d * p ^ k).totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.mul_pos hd (pow_pos hp.pos k))
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  split_ifs with hdvd
  · have hg := Nat.totient_gcd_mul_totient_mul d (p ^ k)
    obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right d (p ^ k))
    have hj1 : 1 ≤ j := by
      by_contra h
      have h0 : j = 0 := by omega
      rw [h0, pow_zero] at hgj
      have h2 : p ∣ Nat.gcd d (p ^ k) := Nat.dvd_gcd hdvd (dvd_pow_self p hk.ne')
      rw [hgj] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
    rw [hgj, Nat.totient_prime_pow hp (by omega : 0 < j)] at hg
    have h2 := congrArg (fun n : ℕ => (n : ℝ)) hg
    simp only [Nat.cast_mul, Nat.cast_pow] at h2
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at h2
    have hpj : (p:ℝ) ^ j = (p:ℝ) ^ (j - 1) * p := by
      rw [← pow_succ]; congr 1; omega
    rw [hpj] at h2
    have hpj0 : (0:ℝ) < (p:ℝ) ^ (j - 1) := by positivity
    have hR : ((p:ℝ) - 1) * ((d * p ^ k).totient : ℝ) =
        (p:ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ) := by
      have h3 : (p:ℝ) ^ (j - 1) * (((p:ℝ) - 1) * ((d * p ^ k).totient : ℝ)) =
          (p:ℝ) ^ (j - 1) * ((p:ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ)) := by
        linear_combination h2
      exact mul_left_cancel₀ hpj0.ne' h3
    have hT : ((d * p ^ k).totient : ℝ) = (p:ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ) / ((p:ℝ) - 1) := by
      rw [eq_div_iff (by linarith)]; linarith [hR]
    rw [hT]
    have hne1 : (p:ℝ) - 1 ≠ 0 := by linarith
    have hval : (1:ℝ) / ((p:ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ) / ((p:ℝ) - 1)) -
        1 / ((d.totient : ℝ) * ((p ^ k).totient : ℝ)) =
        -(1 / ((p : ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ))) := by
      field_simp
      ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)]
  · have hcop : Nat.Coprime d (p ^ k) :=
      Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).2 hdvd).symm
    rw [Nat.totient_mul hcop, Nat.cast_mul, sub_self, abs_zero]

/-- The multiples of a prime `p` in `[1, K]`: `∑_{d ≤ K, p ∣ d} 1/φ(d) ≤ (1/(p-1)) ∑_{m ≤ K} 1/φ(m)`. -/
theorem sum_mult_totient (p K : ℕ) (hp : p.Prime) :
    ∑ d ∈ Icc 1 K, (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) ≤
      (1 / ((p : ℝ) - 1)) * ∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ) := by
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hsub : (Icc 1 K).filter (fun n => p ∣ n) ⊆ (Icc 1 K).image (fun m => p * m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hn
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    simp only [Finset.mem_Icc]
    exact ⟨hk, le_trans (Nat.le_mul_of_pos_left k hp.pos) h2⟩
  calc ∑ n ∈ (Icc 1 K).filter (fun n => p ∣ n), (1 : ℝ) / (n.totient : ℝ)
      ≤ ∑ n ∈ (Icc 1 K).image (fun m => p * m), (1 : ℝ) / (n.totient : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
        positivity
    _ = ∑ m ∈ Icc 1 K, (1 : ℝ) / ((p * m).totient : ℝ) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hp.pos hab
    _ ≤ ∑ m ∈ Icc 1 K, 1 / ((p : ℝ) - 1) * (1 / (m.totient : ℝ)) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm0 : 0 < m := by simp only [Finset.mem_Icc] at hm; omega
        have hsup := Nat.totient_super_multiplicative p m
        rw [Nat.totient_prime hp] at hsup
        have hsupR : ((p:ℝ) - 1) * (m.totient : ℝ) ≤ ((p * m).totient : ℝ) := by
          have h3 := (Nat.cast_le (α := ℝ)).2 hsup
          rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at h3
          exact h3
        have hφm : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.2 hm0
        have hp1' : (0:ℝ) < (p:ℝ) - 1 := by linarith
        have hpos : (0:ℝ) < ((p:ℝ) - 1) * (m.totient : ℝ) := mul_pos hp1' hφm
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le hpos hsupR

/-- Geometric sum: `∑_{k=1}^{K} p^{-k} ≤ 1/(p-1)` for `p > 1`. -/
theorem geom_le (p : ℝ) (hp : 1 < p) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 / p) ^ k ≤ 1 / (p - 1) := by
  have h0 : (0:ℝ) ≤ 1 / p := by positivity
  have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := K + 1) h0 h1
  have hIcc : Icc 1 K = Ico 1 (K + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  refine le_trans h (le_of_eq ?_)
  have hp0 : p ≠ 0 := by positivity
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp

/-- Telescoping: `∑_{p=a}^{a+n} 1/((p-1)(p-2)) = 1/(a-2) - 1/(a+n-1)` for `a ≥ 3`. -/
theorem tele_eq (a : ℕ) (ha : 3 ≤ a) (n : ℕ) :
    ∑ p ∈ Icc a (a + n), (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) =
      1 / ((a : ℝ) - 2) - 1 / ((a : ℝ) + n - 1) := by
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  induction n with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero]
    have h1 : (a:ℝ) - 1 ≠ 0 := by linarith
    have h2 : (a:ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih]
    have hm0 : (0:ℝ) ≤ m := by positivity
    have h1 : (a:ℝ) + m - 1 ≠ 0 := by linarith
    have h2 : (a:ℝ) + m ≠ 0 := by linarith
    have h3 : (a:ℝ) - 2 ≠ 0 := by linarith
    push_cast
    rw [show (a:ℝ) + m + 1 - 1 = a + m by ring, show (a:ℝ) + m + 1 - 2 = a + m - 1 by ring,
      show (a:ℝ) + (m + 1) - 1 = a + m by ring]
    field_simp
    ring

theorem tele_le (a b : ℕ) (ha : 3 ≤ a) :
    ∑ p ∈ Icc a b, (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) ≤ 1 / ((a : ℝ) - 2) := by
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  rcases Nat.lt_or_ge b a with hb | hb
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have : (0:ℝ) < (a:ℝ) - 2 := by linarith
    positivity
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [tele_eq a ha n]
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hpos : (0:ℝ) < (a:ℝ) + n - 1 := by linarith
    have : (0:ℝ) ≤ 1 / ((a:ℝ) + n - 1) := by positivity
    linarith

theorem abs_RZ_le (Z : ℝ) (d : ℕ) : |ArcsMS.RZ Z d| ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> simp

theorem RZ_nonneg (Z : ℝ) (d : ℕ) : 0 ≤ ArcsMS.RZ Z d := by
  unfold ArcsMS.RZ; split_ifs <;> simp

theorem RZ_le_one (Z : ℝ) (d : ℕ) : ArcsMS.RZ Z d ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> simp

theorem le_log_of_exp_le {x a : ℝ} (hx : Real.exp a ≤ x) : a ≤ Real.log x := by
  have h0 : 0 < Real.exp a := Real.exp_pos a
  have := Real.log_le_log h0 hx
  rwa [Real.log_exp] at this

/-- The inner sum over `d` for a fixed `ℓ` with `Λ(ℓ) R_Z(ℓ) ≠ 0`. -/
theorem per_l (Z : ℝ) (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 K) (l : ℕ)
    (hb : ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0) :
    ∑ d ∈ S, |mu d * ArcsMS.RZ Z d| * |ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l| *
        |(1 : ℝ) / ((d * l).totient : ℝ) - 1 / ((d.totient : ℝ) * (l.totient : ℝ))| ≤
      (∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ)) *
        (ArithmeticFunction.vonMangoldt l / ((l.totient : ℝ) * (l.minFac : ℝ) * ((l.minFac : ℝ) - 1))) := by
  have hΛ : ArithmeticFunction.vonMangoldt l ≠ 0 := left_ne_zero_of_mul hb
  obtain ⟨p, k, hp, hk, rfl⟩ :=
    (isPrimePow_nat_iff l).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
  rw [Nat.Prime.pow_minFac hp hk.ne']
  have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt (p ^ k) := ArithmeticFunction.vonMangoldt_nonneg
  have hb' : |ArithmeticFunction.vonMangoldt (p ^ k) * ArcsMS.RZ Z (p ^ k)| ≤
      ArithmeticFunction.vonMangoldt (p ^ k) := by
    rw [abs_mul, abs_of_nonneg hΛ0]
    calc ArithmeticFunction.vonMangoldt (p ^ k) * |ArcsMS.RZ Z (p ^ k)|
        ≤ ArithmeticFunction.vonMangoldt (p ^ k) * 1 := mul_le_mul_of_nonneg_left (abs_RZ_le _ _) hΛ0
      _ = ArithmeticFunction.vonMangoldt (p ^ k) := mul_one _
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hφl : (0:ℝ) < (p ^ k).totient := by exact_mod_cast Nat.totient_pos.2 (pow_pos hp.pos k)
  have hterm : ∀ d ∈ S, |mu d * ArcsMS.RZ Z d| * |ArithmeticFunction.vonMangoldt (p ^ k) * ArcsMS.RZ Z (p ^ k)| *
        |(1 : ℝ) / ((d * p ^ k).totient : ℝ) - 1 / ((d.totient : ℝ) * ((p ^ k).totient : ℝ))| ≤
      ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) *
        (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) := by
    intro d hd
    have hd0 : 0 < d := by
      have := hS hd
      simp only [Finset.mem_Icc] at this
      omega
    have hmu : |mu d * ArcsMS.RZ Z d| ≤ 1 := by
      rw [abs_mul]
      have h1 : |mu d| ≤ 1 := by
        unfold mu
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      calc |mu d| * |ArcsMS.RZ Z d| ≤ 1 * 1 := mul_le_mul h1 (abs_RZ_le _ _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _
    have hδ := delta_le p k d hp hk hd0
    have hφd : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd0
    calc |mu d * ArcsMS.RZ Z d| * |ArithmeticFunction.vonMangoldt (p ^ k) * ArcsMS.RZ Z (p ^ k)| *
          |(1 : ℝ) / ((d * p ^ k).totient : ℝ) - 1 / ((d.totient : ℝ) * ((p ^ k).totient : ℝ))|
        ≤ 1 * ArithmeticFunction.vonMangoldt (p ^ k) *
            (if p ∣ d then 1 / ((p : ℝ) * (d.totient : ℝ) * ((p ^ k).totient : ℝ)) else 0) := by
          apply mul_le_mul (mul_le_mul hmu hb' (abs_nonneg _) zero_le_one) hδ (abs_nonneg _)
          rw [one_mul]; exact hΛ0
      _ = ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) *
            (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) := by
          split_ifs
          · field_simp
          · simp
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have hsub : ∑ d ∈ S, (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) ≤
      ∑ d ∈ Icc 1 K, (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => ?_)
    split_ifs
    · positivity
    · exact le_refl 0
  have hm := sum_mult_totient p K hp
  have hc0 : 0 ≤ ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) :=
    div_nonneg hΛ0 (by positivity)
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  calc ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) *
        ∑ d ∈ S, (if p ∣ d then (1 : ℝ) / (d.totient : ℝ) else 0)
      ≤ ArithmeticFunction.vonMangoldt (p ^ k) / ((p : ℝ) * ((p ^ k).totient : ℝ)) *
          ((1 / ((p : ℝ) - 1)) * ∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsub.trans hm) hc0
    _ = (∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ)) *
          (ArithmeticFunction.vonMangoldt (p ^ k) / (((p ^ k).totient : ℝ) * (p : ℝ) * ((p : ℝ) - 1))) := by
        field_simp

/-- The sum over `k` for a fixed prime `p ≤ U`. -/
theorem per_p (p K : ℕ) (hp : p.Prime) (U : ℝ) (hpU : (p:ℝ) ≤ U) :
    ∑ k ∈ Icc 1 K, ArithmeticFunction.vonMangoldt (p ^ k) /
        (((p ^ k).totient : ℝ) * ((p ^ k).minFac : ℝ) * (((p ^ k).minFac : ℝ) - 1)) ≤
      Real.log U * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hlog : Real.log p ≤ Real.log U := Real.log_le_log hp0 hpU
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  have hterm : ∀ k ∈ Icc 1 K, ArithmeticFunction.vonMangoldt (p ^ k) /
        (((p ^ k).totient : ℝ) * ((p ^ k).minFac : ℝ) * (((p ^ k).minFac : ℝ) - 1)) =
      Real.log p / ((p:ℝ) - 1) ^ 2 * (1 / (p:ℝ)) ^ k := by
    intro k hk
    have hk0 : 0 < k := by
      simp only [Finset.mem_Icc] at hk
      omega
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0.ne', ArithmeticFunction.vonMangoldt_apply_prime hp,
      Nat.Prime.pow_minFac hp hk0.ne', Nat.totient_prime_pow hp hk0]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have hpk : (p:ℝ) ^ k = (p:ℝ) ^ (k - 1) * p := by
      rw [← pow_succ]; congr 1; omega
    rw [one_div_pow, hpk]
    have hne2 : (p:ℝ) ^ (k - 1) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hg := geom_le (p:ℝ) hp1 K
  have hc : 0 ≤ Real.log p / ((p:ℝ) - 1) ^ 2 := div_nonneg hlog0 (sq_nonneg _)
  have hq : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have h1 : 0 ≤ 1 / ((p:ℝ) - 1) := by positivity
  calc Real.log p / ((p:ℝ) - 1) ^ 2 * ∑ k ∈ Icc 1 K, (1 / (p:ℝ)) ^ k
      ≤ Real.log p / ((p:ℝ) - 1) ^ 2 * (1 / ((p:ℝ) - 1)) := mul_le_mul_of_nonneg_left hg hc
    _ ≤ Real.log U * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) := by
        rw [div_eq_mul_one_div (Real.log p)]
        apply mul_le_mul_of_nonneg_right _ h1
        exact mul_le_mul_of_nonneg_right hlog (by positivity)

/-- `1/(p-1)^3 ≤ (2/Z) / ((p-1)(p-2))` for `p > Z ≥ 2`. -/
theorem step_b (p : ℕ) (Z : ℝ) (hZ : 2 ≤ Z) (hZp : Z < p) (L : ℝ) (hL : 0 ≤ L) :
    L * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) ≤
      L * (2 / Z) * (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by
  have h2 : 2 < p := by exact_mod_cast (lt_of_le_of_lt hZ hZp)
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h2
  have ha : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hb : (0:ℝ) < (p:ℝ) - 2 := by linarith
  have hZ0 : 0 < Z := by linarith
  have h3 : 1 / ((p:ℝ) - 1) ≤ 2 / Z := by
    rw [div_le_div_iff₀ ha hZ0]; linarith
  have h4 : 1 / ((p:ℝ) - 1) ^ 2 ≤ 1 / (((p:ℝ) - 1) * ((p:ℝ) - 2)) := by
    apply one_div_le_one_div_of_le (mul_pos ha hb)
    nlinarith
  have h5 : (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) ≤
      (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) * (2 / Z) :=
    mul_le_mul h4 h3 (by positivity) (by positivity)
  calc L * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1))
      = L * ((1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1))) := by ring
    _ ≤ L * ((1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) * (2 / Z)) := mul_le_mul_of_nonneg_left h5 hL
    _ = L * (2 / Z) * (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by ring

/-- The frozen `Cof2VrB.W2Defect`, from `Cof2VrB.InvTotient`; `C = 8 e`, `x0 = e`. -/
theorem w2Defect (hI : Cof2VrB.InvTotient) : Cof2VrB.W2Defect := by
  intro κ hκ hκ1
  refine ⟨8 * Real.exp 1, Real.exp 1, by positivity, ?_⟩
  intro x hx N hN
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := le_log_of_exp_le hx
  have hL2 : Real.log x ^ (2:ℝ) = Real.log x ^ 2 := Real.rpow_two _
  rw [hL2]
  have hZdef : Real.exp (Real.log x ^ (1 - κ)) = Rough.Zc x κ := rfl
  rw [hZdef]
  set Z := Rough.Zc x κ with hZ
  have hZe : Real.exp 1 ≤ Z := Real.exp_le_exp.2 (Real.one_le_rpow hL (by linarith))
  have he2 : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hZ27 : (2.7:ℝ) ≤ Z := le_trans he2 hZe
  have hZ0 : 0 < Z := by linarith
  set U : ℝ := x ^ (1 / 5 : ℝ) with hU
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hlogU : Real.log U = (1/5) * Real.log x := by rw [hU, Real.log_rpow hx0]
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  set K := ⌊U⌋₊ with hK
  set S := (Icc 1 K).filter (fun d : ℕ => Nat.Coprime d N) with hS
  have hSsub : S ⊆ Icc 1 K := Finset.filter_subset _ _
  set T1 := ∑ m ∈ Icc 1 K, (1 : ℝ) / (m.totient : ℝ) with hT1
  have hT1le : T1 ≤ Real.exp 1 * (1 + (1/5) * Real.log x) := by rw [← hlogU]; exact hI U hU1
  have hT10 : 0 ≤ T1 := Finset.sum_nonneg (fun m _ => by positivity)
  set H := ∑ l ∈ S, ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l / (l.totient : ℝ) with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun l _ =>
    div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (RZ_nonneg _ _)) (by positivity))
  have hHle : H ≤ Real.log U * T1 := by
    rw [hT1, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun l hl => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun i _ _ => mul_nonneg hlogU0 (by positivity)))
    have hl' := hSsub hl
    simp only [Finset.mem_Icc] at hl'
    have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl'.1
    have hlU : (l:ℝ) ≤ U := (Nat.le_floor_iff (by linarith)).1 hl'.2
    have hΛ : ArithmeticFunction.vonMangoldt l ≤ Real.log U :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (by linarith) hlU)
    have hφ : (0:ℝ) < l.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ hφ.le
    calc ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≤ ArithmeticFunction.vonMangoldt l * 1 :=
          mul_le_mul_of_nonneg_left (RZ_le_one _ _) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log U := by rw [mul_one]; exact hΛ
  have hLU : Real.log U * T1 ≤ Real.exp 1 * Real.log x ^ 2 := by
    rw [hlogU]
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hL0 : 0 ≤ Real.log x := by linarith
    have hL1 : 0 ≤ Real.log x - 1 := by linarith
    calc 1 / 5 * Real.log x * T1 ≤ 1 / 5 * Real.log x * (Real.exp 1 * (1 + 1 / 5 * Real.log x)) :=
          mul_le_mul_of_nonneg_left hT1le (by linarith)
      _ ≤ Real.exp 1 * Real.log x ^ 2 := by
          nlinarith [mul_nonneg he.le (mul_nonneg hL0 hL1), mul_nonneg he.le hL0]
  -- the decomposition `J = D H + E`
  have hdecomp : (∑ d ∈ S, ∑ l ∈ S, mu d * ArcsMS.RZ Z d * ArithmeticFunction.vonMangoldt l *
        ArcsMS.RZ Z l / ((d * l).totient : ℝ)) =
      Rough.Dsum x κ N * H + ∑ d ∈ S, ∑ l ∈ S, (mu d * ArcsMS.RZ Z d) *
        (ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l) *
          ((1 : ℝ) / ((d * l).totient : ℝ) - 1 / ((d.totient : ℝ) * (l.totient : ℝ))) := by
    have hD : Rough.Dsum x κ N = ∑ d ∈ S, ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) /
        (d.totient : ℝ) := rfl
    rw [hD, hH, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold mu
    ring
  rw [hdecomp]
  set E := ∑ d ∈ S, ∑ l ∈ S, (mu d * ArcsMS.RZ Z d) *
        (ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l) *
          ((1 : ℝ) / ((d * l).totient : ℝ) - 1 / ((d.totient : ℝ) * (l.totient : ℝ))) with hE
  have hEle : |E| ≤ T1 * ∑ l ∈ S, (if ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0 then
        ArithmeticFunction.vonMangoldt l / ((l.totient : ℝ) * (l.minFac : ℝ) * ((l.minFac : ℝ) - 1))
        else 0) := by
    rw [hE]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun d _ => Finset.abs_sum_le_sum_abs _ _)) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun l hl => ?_)
    split_ifs with hb
    · refine le_trans (le_of_eq ?_) (per_l Z K S hSsub l hb)
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [abs_mul (mu d * ArcsMS.RZ Z d * (ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l)),
        abs_mul (mu d * ArcsMS.RZ Z d)]
    · simp only [ne_eq, not_not] at hb
      rw [mul_zero]
      apply le_of_eq
      refine Finset.sum_eq_zero (fun d _ => ?_)
      rw [hb]; simp
  -- the sum over `ℓ`, reindexed by `(p, k)`
  have hFsum : ∑ l ∈ S, (if ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0 then
        ArithmeticFunction.vonMangoldt l / ((l.totient : ℝ) * (l.minFac : ℝ) * ((l.minFac : ℝ) - 1))
        else 0) ≤ Real.log U * (2 / Z) * (4 / Z) := by
    rw [← Finset.sum_filter]
    set P := (Icc 1 K).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)) with hP
    set f : ℕ → ℝ := fun l => ArithmeticFunction.vonMangoldt l /
      ((l.totient : ℝ) * (l.minFac : ℝ) * ((l.minFac : ℝ) - 1)) with hf
    have hf0 : ∀ l, 0 ≤ f l := by
      intro l
      have h1 : (1:ℝ) ≤ l.minFac := by exact_mod_cast Nat.minFac_pos l
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    have himg : S.filter (fun l => ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0) ⊆
        (P ×ˢ Icc 1 K).image (fun q : ℕ × ℕ => q.1 ^ q.2) := by
      intro l hl
      rw [Finset.mem_filter] at hl
      obtain ⟨hlS, hb⟩ := hl
      have hl' := hSsub hlS
      simp only [Finset.mem_Icc] at hl'
      have hΛ : ArithmeticFunction.vonMangoldt l ≠ 0 := left_ne_zero_of_mul hb
      have hRZ : ArcsMS.RZ Z l ≠ 0 := right_ne_zero_of_mul hb
      obtain ⟨p, k, hp, hk, hpk⟩ :=
        (isPrimePow_nat_iff l).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      refine Finset.mem_image.2 ⟨(p, k), ?_, hpk⟩
      have hpl : p ≤ l := by
        rw [← hpk]
        exact Nat.le_self_pow hk.ne' p
      have hkl : k ≤ l := by
        rw [← hpk]
        exact (Nat.lt_pow_self hp.one_lt).le
      have hZp : Z < (p : ℝ) := by
        unfold ArcsMS.RZ at hRZ
        split_ifs at hRZ with hall
        · exact hall p (Nat.mem_primeFactors.2 ⟨hp, by rw [← hpk]; exact dvd_pow_self p hk.ne', by omega⟩)
        · exact absurd rfl hRZ
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.one_lt.le, le_trans hpl hl'.2⟩,
        hp, hZp⟩, Finset.mem_Icc.2 ⟨hk, le_trans hkl hl'.2⟩⟩
    have hM2 : 2 ≤ ⌊Z⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hMZ : Z < (⌊Z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Z
    have hPsub : P ⊆ Icc (⌊Z⌋₊ + 1) K := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      have h1 : ⌊Z⌋₊ < p := (Nat.floor_lt hZ0.le).2 hp.2.2
      rw [Finset.mem_Icc]
      exact ⟨h1, hp.1.2⟩
    calc ∑ l ∈ S.filter (fun l => ArithmeticFunction.vonMangoldt l * ArcsMS.RZ Z l ≠ 0), f l
        ≤ ∑ l ∈ (P ×ˢ Icc 1 K).image (fun q : ℕ × ℕ => q.1 ^ q.2), f l :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => hf0 i)
      _ ≤ ∑ q ∈ P ×ˢ Icc 1 K, f (q.1 ^ q.2) := Finset.sum_image_le_of_nonneg (fun u _ => hf0 u)
      _ = ∑ p ∈ P, ∑ k ∈ Icc 1 K, f (p ^ k) := Finset.sum_product _ _ _
      _ ≤ ∑ p ∈ P, Real.log U * (1 / ((p:ℝ) - 1) ^ 2) * (1 / ((p:ℝ) - 1)) := by
          refine Finset.sum_le_sum (fun p hpP => ?_)
          rw [Finset.mem_filter, Finset.mem_Icc] at hpP
          have hpU : (p:ℝ) ≤ U := (Nat.le_floor_iff (by linarith)).1 hpP.1.2
          exact per_p p K hpP.2.1 U hpU
      _ ≤ ∑ p ∈ P, Real.log U * (2 / Z) * (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by
          refine Finset.sum_le_sum (fun p hpP => ?_)
          rw [Finset.mem_filter] at hpP
          exact step_b p Z (by linarith) hpP.2.2 _ hlogU0
      _ = Real.log U * (2 / Z) * ∑ p ∈ P, (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by
          rw [Finset.mul_sum]
      _ ≤ Real.log U * (2 / Z) * (4 / Z) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlogU0 (by positivity))
          have h3 : 3 ≤ ⌊Z⌋₊ + 1 := by omega
          calc ∑ p ∈ P, (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2)))
              ≤ ∑ p ∈ Icc (⌊Z⌋₊ + 1) K, (1 / (((p:ℝ) - 1) * ((p:ℝ) - 2))) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun i hi _ => ?_)
                rw [Finset.mem_Icc] at hi
                have : (3:ℝ) ≤ i := by exact_mod_cast le_trans h3 hi.1
                have h1 : (0:ℝ) < (i:ℝ) - 1 := by linarith
                have h2 : (0:ℝ) < (i:ℝ) - 2 := by linarith
                positivity
            _ ≤ 1 / (((⌊Z⌋₊ + 1 : ℕ) : ℝ) - 2) := tele_le _ K h3
            _ ≤ 4 / Z := by
                push_cast
                have hM : (2:ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hM2
                have hpos : (0:ℝ) < (⌊Z⌋₊ : ℝ) + 1 - 2 := by linarith
                rw [div_le_div_iff₀ hpos hZ0]
                linarith
  -- assembly
  have hD0 : 0 ≤ |Rough.Dsum x κ N| := abs_nonneg _
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc |Rough.Dsum x κ N * H + E| ≤ |Rough.Dsum x κ N| * H + |E| := by
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_of_nonneg hH0]
    _ ≤ |Rough.Dsum x κ N| * (Real.exp 1 * Real.log x ^ 2) +
          T1 * (Real.log U * (2 / Z) * (4 / Z)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hHle.trans hLU) hD0
        · exact hEle.trans (mul_le_mul_of_nonneg_left hFsum hT10)
    _ = |Rough.Dsum x κ N| * (Real.exp 1 * Real.log x ^ 2) + 8 * (Real.log U * T1) / Z ^ 2 := by
        field_simp
        ring
    _ ≤ |Rough.Dsum x κ N| * (Real.exp 1 * Real.log x ^ 2) +
          8 * (Real.exp 1 * Real.log x ^ 2) / Z ^ 2 := by
        apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [hLU]
    _ ≤ 8 * Real.exp 1 * Real.log x ^ 2 * |Rough.Dsum x κ N| + 8 * Real.exp 1 * Real.log x ^ 2 / Z ^ 2 := by
        have h7 : 0 ≤ Real.exp 1 * Real.log x ^ 2 * |Rough.Dsum x κ N| := by positivity
        have h8 : 8 * (Real.exp 1 * Real.log x ^ 2) / Z ^ 2 = 8 * Real.exp 1 * Real.log x ^ 2 / Z ^ 2 := by
          ring
        rw [h8]
        nlinarith

end W2D1109

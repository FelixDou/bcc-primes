import HeadPlan602

namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd EngineHead
open scoped BigOperators
noncomputable section

open Classical in
def boxSum (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ) (a b : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
        ((if rawQ ν a b m kk r s then 1 else 0) -
          Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b)

open Classical in
def boxAbs (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ) (a b : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
        ((if rawQ ν a b m kk r s then 1 else 0) +
          (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
            then 1 else 0) +
          ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖)

lemma norm_box_le (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (α β : ℤ → ℂ) (a b : ℕ) : ‖boxSum k L A0 ν M N α β a b‖ ≤ boxAbs k L A0 ν M N α β a b := by
  classical
  unfold boxSum boxAbs
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kk _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  simp only [norm_mul, Complex.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := norm_sub_le ((if rawQ ν a b m kk r s then 1 else 0) : ℂ)
    (Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b)
  have hi : ‖((if rawQ ν a b m kk r s then 1 else 0) : ℂ)‖ =
      (if rawQ ν a b m kk r s then 1 else 0 : ℝ) := by split_ifs <;> simp
  rw [hi] at ht
  have haux : (0 : ℝ) ≤
      if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
        then 1 else 0 := by split_ifs <;> norm_num
  linarith

lemma sig_norm_le (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  classical
  unfold sig
  rw [norm_prod]
  calc
    _ ≤ ∏ _p ∈ n.primeFactors, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hξ p)
    _ = 1 := by simp

lemma eta_support (k : Kern) (hY : 0 < k.Y)
    (hsupp : ∀ u, u < 1 ∨ 4 < u → k.η u = 0)
    (a : ℕ) (ha : k.η ((a : ℝ) / k.Y) ≠ 0) :
    k.Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * k.Y := by
  have hlo : 1 ≤ (a : ℝ) / k.Y := le_of_not_gt (fun h => ha (hsupp _ (Or.inl h)))
  have hhi : (a : ℝ) / k.Y ≤ 4 := le_of_not_gt (fun h => ha (hsupp _ (Or.inr h)))
  constructor
  · simpa only [one_mul] using (le_div_iff₀ hY).mp hlo
  · exact (div_le_iff₀ hY).mp hhi

open Classical in
def badPairs (X : Data) (Y : ℝ) : Finset (Tup X × Tup X) :=
  Finset.univ.filter (fun ab => ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
    (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)

open Classical in
def pairTerm (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) (a b : Tup X) : ℂ :=
  if Nat.Coprime (aval a) (aval b) then 0 else
    sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
      ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        boxSum k L A0 ν M N α β (aval a) (aval b)

lemma normalized_bound (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N ηm R : ℝ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (hY : 0 < k.Y) (hR : 0 ≤ R)
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hη : ∀ u, |k.η u| ≤ ηm)
    (hsupp : ∀ u, u < 1 ∨ 4 < u → k.η u = 0)
    (hbox : ∀ a b : Tup X,
      k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) ≠ 0 →
      ‖boxSum k L A0 ν M N α β (aval a) (aval b)‖ ≤ R) :
    ‖gcdSum X k L A0 ν M N ξ α β‖ ≤
      (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((badPairs X k.Y).card : ℝ) * ηm ^ 2 * R := by
  classical
  have hη0 : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hterm (a b : Tup X) : ‖pairTerm X k L A0 ν M N ξ α β a b‖ ≤
      if (a, b) ∈ badPairs X k.Y then ηm ^ 2 * R else 0 := by
    by_cases hcp : Nat.Coprime (aval a) (aval b)
    · simp only [pairTerm, if_pos hcp, norm_zero]
      split_ifs <;> positivity
    by_cases he : k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) = 0
    · simp only [pairTerm, if_neg hcp, he, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
      split_ifs <;> positivity
    have ha := eta_support k hY hsupp (aval a) (left_ne_zero_of_mul he)
    have hb := eta_support k hY hsupp (aval b) (right_ne_zero_of_mul he)
    have hab : (a, b) ∈ badPairs X k.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp, ha.2, hb.2⟩
    rw [if_pos hab]
    unfold pairTerm
    rw [if_neg hcp]
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hs : ‖sig ξ (aval a)‖ * ‖sig ξ (aval b)‖ ≤ 1 := by
      nlinarith [sig_norm_le ξ hξ (aval a), sig_norm_le ξ hξ (aval b),
        norm_nonneg (sig ξ (aval a)), norm_nonneg (sig ξ (aval b)),
        mul_le_mul (sig_norm_le ξ hξ (aval a)) (sig_norm_le ξ hξ (aval b))
          (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    have heη : |k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y)| ≤ ηm ^ 2 := by
      rw [abs_mul]
      nlinarith [mul_le_mul (hη ((aval a : ℝ) / k.Y)) (hη ((aval b : ℝ) / k.Y))
        (abs_nonneg _) hη0]
    calc
      _ ≤ 1 * ηm ^ 2 * R := by
        apply mul_le_mul
        · exact mul_le_mul hs (by simpa only [abs_mul] using heη) (by positivity) (by norm_num)
        · exact hbox a b he
        · exact norm_nonneg _
        · positivity
      _ = _ := by ring
  have hp : 0 ≤ ∏ i : Fin X.K, Vb X i ^ 2 := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  have heq : gcdSum X k L A0 ν M N ξ α β =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ ab : Tup X × Tup X, pairTerm X k L A0 ν M N ξ α β ab.1 ab.2 := by
    rw [Fintype.sum_prod_type]
    rfl
  calc
    _ = (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ *
        ‖∑ ab : Tup X × Tup X, pairTerm X k L A0 ν M N ξ α β ab.1 ab.2‖ := by
      rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    _ ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ *
        (∑ ab : Tup X × Tup X, if ab ∈ badPairs X k.Y then ηm ^ 2 * R else 0) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => hterm ab.1 ab.2)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [mul_assoc]

end
end HeadGcd642

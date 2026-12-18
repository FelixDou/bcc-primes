import Cof2T3
noncomputable section
open Finset Real Dirty EngineEnd
namespace CofT3Point1099
theorem chain (c : ℝ) (hc : 2 ≤ c) (X : Data) (hw : ∀ i : Fin X.K, 0 < X.w i)
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) :
    ∀ (n : ℕ) (i j : Fin X.K), (j : ℕ) = (i : ℕ) + 1 + n → c * X.w i ≤ X.w j := by
  intro n
  induction n with
  | zero =>
    intro i j h
    have := hsp i j (by omega)
    nlinarith [hw i]
  | succ n ih =>
    intro i j h
    have hj : (j : ℕ) - 1 < X.K := by omega
    have h1 := ih i ⟨(j : ℕ) - 1, hj⟩ (by simp only; omega)
    have h2 := hsp ⟨(j : ℕ) - 1, hj⟩ j (by simp only; omega)
    nlinarith [hw ⟨(j : ℕ) - 1, hj⟩]

theorem bands_of (c θ Cflat x : ℝ) (hc : 2 ≤ c) (hC : 0 < Cflat) (hL : 1 < Real.log x) (X : Data)
    (hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hflat : ∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i)
    (hθ : ∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) :
    TypeI.Bands X x θ (Real.log x ^ Cflat) := by
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hw : ∀ i : Fin X.K, 0 < X.w i := fun i => lt_of_lt_of_le (mul_pos hC hLL) (hflat i)
  have hmem : ∀ (i : Fin X.K) (p : ℕ), p ∈ P X i →
      Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
    intro i p hp
    have hp' : p ∈ X.band i := (Finset.mem_filter.1 hp).1
    rw [hband i, Finset.mem_filter, Finset.mem_range] at hp'
    refine ⟨hp'.2.2, ?_⟩
    have h1 : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by omega
    exact le_trans (Nat.cast_le.2 h1) (Nat.floor_le (Real.exp_pos _).le)
  have hlt : ∀ i j : Fin X.K, (i : ℕ) < (j : ℕ) → Disjoint (P X i) (P X j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := chain c hc X hw hsp ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
    have h2 := (hmem i p hpi).2
    have h3 := (hmem j p hpj).1
    have h4 : Real.exp (c * X.w i) ≤ Real.exp (X.w j) := Real.exp_le_exp.2 h1
    linarith
  refine ⟨Real.one_le_rpow hL.le hC.le, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  · intro i p hp
    obtain ⟨h1, h2⟩ := hmem i p hp
    constructor
    · have : Real.log x ^ Cflat = Real.exp (Cflat * Real.log (Real.log x)) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      rw [this]
      exact lt_of_le_of_lt (Real.exp_le_exp.2 (hflat i)) h1
    · exact le_trans h2 (Real.exp_le_exp.2 (hθ i))

/-- A tuple can be recovered prime by prime from its product in disjoint bands. -/
theorem tuple_product_injective (X : Dirty.Data)
    (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) :
    Function.Injective (@TypeI.av X) := by
  classical
  intro a b hab
  funext i
  apply Subtype.ext
  have hai : (a i).val.Prime := (Finset.mem_filter.mp (a i).property).2
  have hadvd : (a i).val ∣ TypeI.av a := Finset.dvd_prod_of_mem _ (mem_univ i)
  rw [hab] at hadvd
  obtain ⟨j, _, hj⟩ := (hai.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hadvd
  have hbj : (b j).val.Prime := (Finset.mem_filter.mp (b j).property).2
  have hp : (a i).val = (b j).val := (Nat.prime_dvd_prime_iff_eq hai hbj).mp hj
  have hij : i = j := by
    by_contra hne
    have hd := Finset.disjoint_left.mp (hdis i j hne)
    have hm : (a i).val ∈ Dirty.P X j := hp ▸ (b j).property
    exact hd (a i).property hm
  subst j
  exact hp

theorem fb_divisor_bound (X : Dirty.Data) (ξ γ : ℕ → ℂ) (N : ℕ)
    (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) (hN : 1 ≤ N) :
    ‖TypeI.Fb X ξ γ N‖ ≤ (N.divisors.card : ℝ) := by
  classical
  let S := (Finset.univ : Finset ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i})).filter
    (fun a => TypeI.av a ∣ N)
  have hnorm : ‖TypeI.Fb X ξ γ N‖ ≤ (S.card : ℝ) := by
    unfold TypeI.Fb
    rw [← Finset.sum_filter]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ a ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro a _
        rw [norm_mul]
        exact (mul_le_mul (hξ _) (hγ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _ = (S.card : ℝ) := by simp
  have hcard : S.card ≤ N.divisors.card := by
    apply Finset.card_le_card_of_injOn (@TypeI.av X)
    · intro a ha
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2, by omega⟩
    · exact (tuple_product_injective X hdis).injOn
  exact hnorm.trans (by exact_mod_cast hcard)

theorem sig_bound (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

lemma cU_bounds (U : ℝ) (k : ℕ) : 0 ≤ Cof2Plan.cU U k ∧ Cof2Plan.cU U k ≤ log k := by
  unfold Cof2Plan.cU
  constructor
  · exact sum_nonneg (fun l _ => by
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_refl 0)
  · calc
      _ ≤ ∑ l ∈ k.divisors, ArithmeticFunction.vonMangoldt l := by
        apply sum_le_sum
        intro l _
        split_ifs
        · exact le_refl _
        · exact ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := ArithmeticFunction.vonMangoldt_sum

lemma rz_bound (Z : ℝ) (n : ℕ) : |ArcsMS.RZ Z n| ≤ 1 := by
  unfold ArcsMS.RZ
  split_ifs <;> norm_num

lemma mu_bound (d : ℕ) : |Cof2Plan.mu d| ≤ 1 := by
  unfold Cof2Plan.mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

lemma coef_bound (x κ : ℝ) (d k : ℕ) : |Cof2T3.coef x κ d k| ≤ log k := by
  have hcu := cU_bounds (x^(1/5:ℝ)) k
  have hleft : |if x^(1/5:ℝ) < (d:ℝ) then Cof2Plan.mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0| ≤ 1 := by
    split_ifs
    · rw [abs_mul]
      exact (mul_le_mul (mu_bound d) (rz_bound _ d) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · norm_num
  unfold Cof2T3.coef
  rw [abs_mul, abs_mul, abs_of_nonneg hcu.1]
  calc
    _ ≤ 1 * (Cof2Plan.cU (x^(1/5:ℝ)) k * 1) :=
      mul_le_mul hleft (mul_le_mul_of_nonneg_left (rz_bound _ k) hcu.1) (mul_nonneg hcu.1 (abs_nonneg _)) zero_le_one
    _ ≤ _ := by simpa using hcu.2

lemma term_bound (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ)
    (d k : ℕ) (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (hN : 1 ≤ ((fa:ℤ)*(d*k:ℕ)+ν).toNat) :
    ‖Cof2T3.term X ξ γ fa ν x κ d k‖ ≤ log k *
      ((((fa:ℤ)*(d*k:ℕ)+ν).toNat).divisors.card:ℝ) := by
  unfold Cof2T3.term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (coef_bound x κ d k)
    (fb_divisor_bound X (sig ξ) γ _ hdis (sig_bound ξ hξ) hγ hN)
    (norm_nonneg _) (log_natCast_nonneg k)

end CofT3Point1099

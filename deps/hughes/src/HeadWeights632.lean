import HeadPlan602

namespace HeadWeights632
open Dirty EngineEnd
open scoped BigOperators
noncomputable section

lemma prime_coord (X : Data) (a : Tup X) (i : Fin X.K) : (a i).val.Prime :=
  (Finset.mem_filter.mp (a i).property).2

lemma vb_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  unfold Vb
  exact Finset.sum_nonneg fun p _ => by positivity

lemma aval_pos (X : Data) (a : Tup X) : 0 < aval a := by
  unfold aval
  exact Finset.prod_pos fun i _ => (prime_coord X a i).pos

/-- The probability weight on a tuple, in the positive-band case. -/
def wt (X : Data) (a : Tup X) : ℝ := ∏ i, (1 : ℝ) / ((a i).val * Vb X i)

lemma wt_nonneg (X : Data) (a : Tup X) : 0 ≤ wt X a := by
  unfold wt
  exact Finset.prod_nonneg fun i _ => one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (vb_nonneg X i))

lemma wt_factor (X : Data) (a : Tup X) :
    wt X a = ((aval a : ℝ) * ∏ i, Vb X i)⁻¹ := by
  simp only [wt, one_div, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
    aval, Nat.cast_prod]

lemma wt_identity (X : Data) (hV : ∀ i, 0 < Vb X i) (a b : Tup X) :
    ((∏ i, Vb X i ^ 2 : ℝ))⁻¹ =
      (aval a : ℝ) * (aval b : ℝ) * (wt X a * wt X b) := by
  have ha : (aval a : ℝ) ≠ 0 := by exact_mod_cast (aval_pos X a).ne'
  have hb : (aval b : ℝ) ≠ 0 := by exact_mod_cast (aval_pos X b).ne'
  have hv : (∏ i, Vb X i) ≠ 0 := (Finset.prod_pos fun i _ => hV i).ne'
  rw [wt_factor, wt_factor, Finset.prod_pow]
  field_simp

lemma coord_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (i : Fin X.K) :
    (∑ q : {p : ℕ // p ∈ P X i}, (1 : ℝ) / ((q : ℕ) * Vb X i)) = 1 := by
  calc
    (∑ q : {p : ℕ // p ∈ P X i}, (1 : ℝ) / ((q : ℕ) * Vb X i)) =
        (∑ q : {p : ℕ // p ∈ P X i}, (1 : ℝ) / (q : ℕ)) / Vb X i := by
      simp only [div_mul_eq_div_div, Finset.sum_div]
    _ = Vb X i / Vb X i := by
      congr 1
      simpa only [Vb] using (Finset.sum_coe_sort (P X i) (fun p => (1 : ℝ) / p))
    _ = 1 := div_self (hV i).ne'

lemma total_mass (X : Data) (hV : ∀ i, 0 < Vb X i) :
    ∑ a : Tup X, wt X a = 1 := by
  simp only [wt]
  rw [← Fintype.prod_sum (fun (i : Fin X.K) (q : {p : ℕ // p ∈ P X i}) =>
    (1 : ℝ) / ((q : ℕ) * Vb X i))]
  simp only [coord_mass X hV, Finset.prod_const_one]

lemma marginal (X : Data) (hV : ∀ i, 0 < Vb X i) (i : Fin X.K)
    (p : ℕ) (hp : p ∈ P X i) :
    (∑ a : Tup X, if (a i).val = p then wt X a else 0) = (1 : ℝ) / (p * Vb X i) := by
  classical
  let g (j : Fin X.K) (q : {p : ℕ // p ∈ P X j}) : ℝ :=
    if j = i then (if q.val = p then 1 / (q.val * Vb X j) else 0)
    else 1 / (q.val * Vb X j)
  have hg (a : Tup X) :
      (∏ j, g j (a j)) = if (a i).val = p then wt X a else 0 := by
    by_cases ha : (a i).val = p
    · rw [if_pos ha]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [g, ha]
      · simp [g, hj]
    · rw [if_neg ha]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g, ha]
  calc
    (∑ a : Tup X, if (a i).val = p then wt X a else 0) =
        ∑ a : Tup X, ∏ j, g j (a j) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (hg a).symm
    _ = ∏ j, ∑ q : {p : ℕ // p ∈ P X j}, g j q := (Fintype.prod_sum g).symm
    _ = ∑ q : {p : ℕ // p ∈ P X i}, g i q := by
      apply Finset.prod_eq_single i
      · intro j _ hji
        simpa only [g, if_neg hji] using coord_mass X hV j
      · simp
    _ = (1 : ℝ) / (p * Vb X i) := by
      rw [Fintype.sum_eq_single (⟨p, hp⟩ : {p : ℕ // p ∈ P X i})]
      · simp [g]
      · intro q hq
        have hqp : q.val ≠ p := fun h => hq (Subtype.ext h)
        simp [g, hqp]

lemma shared_prime (X : Data) (a b : Tup X) (hab : ¬ Nat.Coprime (aval a) (aval b)) :
    ∃ i j : Fin X.K, ∃ p ∈ P X i ∩ P X j, (a i).val = p ∧ (b j).val = p := by
  classical
  have hg : Nat.gcd (aval a) (aval b) ≠ 1 := by simpa only [Nat.coprime_iff_gcd_eq_one] using hab
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpa : p ∣ aval a := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ aval b := hpg.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (a i).val)).mp hpa
  obtain ⟨j, _, hj⟩ := (hp.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hpb
  have hai : (a i).val = p := ((prime_coord X a i).eq_one_or_self_of_dvd p hi).resolve_left hp.ne_one |>.symm
  have hbj : (b j).val = p := ((prime_coord X b j).eq_one_or_self_of_dvd p hj).resolve_left hp.ne_one |>.symm
  exact ⟨i, j, p, Finset.mem_inter.mpr ⟨hai ▸ (a i).property, hbj ▸ (b j).property⟩, hai, hbj⟩

end
end HeadWeights632

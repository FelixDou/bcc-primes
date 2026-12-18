import TypeIDefs

namespace ProgressionProof893
open Dirty TypeI Finset

abbrev Tuple893 (X : Data) := (i : Fin X.K) → {p : ℕ // p ∈ P X i}

lemma avPositive893 {X : Data} (a : Tuple893 X) : 0 < av a := by
  apply prod_pos
  intro i _
  exact (mem_filter.mp (a i).property).2.pos

lemma reciprocalMass893 (X : Data) :
    (∑ a : Tuple893 X, (1 : ℝ) / av a) = ∏ i, Vb X i := by
  classical
  calc (∑ a : Tuple893 X, (1 : ℝ) / av a)
      = ∑ a : Tuple893 X, ∏ i, (1 : ℝ) / (a i).val := by
        apply sum_congr rfl
        intro a _
        simp [av, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    _ = ∏ i, ∑ p : {p : ℕ // p ∈ P X i}, (1 : ℝ) / p.val :=
        (Fintype.prod_sum (fun (i : Fin X.K) (p : {p : ℕ // p ∈ P X i}) => (1 : ℝ) / p.val)).symm
    _ = ∏ i, Vb X i := by
        apply prod_congr rfl
        intro i _
        exact Finset.sum_coe_sort (P X i) (fun p => (1 : ℝ) / p)

lemma massBound893 (X : Data) (K : ℕ) (hK : X.K = K) (v : ℝ)
    (hV : ∀ i, Vb X i ≤ v) : (∑ a : Tuple893 X, (1 : ℝ) / av a) ≤ max v 0 ^ K := by
  classical
  rw [reciprocalMass893]
  calc (∏ i, Vb X i) ≤ ∏ _i : Fin X.K, max v 0 := by
        apply prod_le_prod₀
        · intro i _
          exact sum_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
        · intro i _
          exact (hV i).trans (le_max_left _ _)
    _ = max v 0 ^ K := by simp [hK]

lemma packingCard893 (S : Finset ℕ) (M D : ℕ)
    (hM : ∀ n ∈ S, n ≤ M)
    (hcong : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD D]) :
    S.card ≤ M / D + 1 := by
  classical
  calc S.card ≤ (range (M / D + 1)).card := by
        apply card_le_card_of_injOn (fun n : ℕ => n / D)
        · intro n hn
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hM n hn)))
        · intro a ha b hb he
          have hm : a % D = b % D := hcong a ha b hb
          have ha' := Nat.mod_add_div a D
          have hb' := Nat.mod_add_div b D
          change a / D = b / D at he
          rw [hm, he] at ha'
          exact ha'.symm.trans hb'
    _ = M / D + 1 := card_range _

lemma supportedCoprime893 {X : Data} (a : Tuple893 X) (y N : ℕ) (ν : ℤ)
    (ha : av a ∣ N) (hN : (N : ℤ) ≡ ν [ZMOD (y : ℤ)])
    (hν : Nat.Coprime y ν.natAbs ∨ ∀ i, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) :
    Nat.Coprime (av a) y := by
  classical
  apply Nat.coprime_of_dvd
  intro p hp hpa hpy
  have hpN : p ∣ N := dvd_trans hpa ha
  have hpν : (p : ℤ) ∣ ν := by
    have h1 : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hpN
    have h2 : (p : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr hpy
    have h3 : (y : ℤ) ∣ ν - N := Int.modEq_iff_dvd.mp hN
    have := dvd_add (dvd_trans h2 h3) h1
    simpa using this
  rcases hν with hc | hc
  · have hpd : p ∣ ν.natAbs := Int.natCast_dvd.mp hpν
    have hpo : p ∣ 1 := by
      rw [← hc.gcd_eq_one]
      exact Nat.dvd_gcd hpy hpd
    exact hp.not_dvd_one hpo
  · obtain ⟨i, _hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (a i).val)).mp hpa
    have hq : ((a i).val).Prime := (mem_filter.mp (a i).property).2
    have he : p = (a i).val := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpi
    exact hc i (a i).val (a i).property (he ▸ hpν)

lemma oneTupleCount893 {X : Data} (a : Tuple893 X) (y : ℕ) (ν : ℤ) (Z : ℝ)
    (hZ : 0 ≤ Z)
    (hν : Nat.Coprime y ν.natAbs ∨ ∀ i, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) :
    (((Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => av a ∣ N ∧ (N : ℤ) ≡ ν [ZMOD (y : ℤ)])).card : ℝ)
      ≤ Z / ((av a : ℝ) * y) + 1 := by
  classical
  let S := (Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => av a ∣ N ∧ (N : ℤ) ≡ ν [ZMOD (y : ℤ)])
  have hcong : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD av a * y] := by
    intro n hn m hm
    obtain ⟨_, hna, hnν⟩ := mem_filter.mp hn
    obtain ⟨_, hma, hmν⟩ := mem_filter.mp hm
    have hc := supportedCoprime893 a y n ν hna hnν hν
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    refine ⟨(Nat.modEq_zero_iff_dvd.mpr hna).trans (Nat.modEq_zero_iff_dvd.mpr hma).symm, ?_⟩
    exact Int.natCast_modEq_iff.mp (hnν.trans hmν.symm)
  have hc : S.card ≤ ⌊Z⌋₊ / (av a * y) + 1 :=
    packingCard893 S ⌊Z⌋₊ (av a * y) (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).2) hcong
  have hcast : (S.card : ℝ) ≤ ((⌊Z⌋₊ / (av a * y) : ℕ) : ℝ) + 1 := by exact_mod_cast hc
  calc (S.card : ℝ) ≤ ((⌊Z⌋₊ / (av a * y) : ℕ) : ℝ) + 1 := hcast
    _ ≤ (⌊Z⌋₊ : ℝ) / ((av a * y : ℕ) : ℝ) + 1 := add_le_add (Nat.cast_div_le (α := ℝ) (m := ⌊Z⌋₊) (n := av a * y)) (le_refl (1 : ℝ))
    _ ≤ Z / ((av a : ℝ) * y) + 1 := by
      rw [Nat.cast_mul]
      exact add_le_add (div_le_div_of_nonneg_right (Nat.floor_le hZ) (by positivity : (0 : ℝ) ≤ (av a : ℝ) * y)) (le_refl (1 : ℝ))

lemma fbNorm893 (X : Data) (ξ γ : ℕ → ℂ)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) (N : ℕ) :
    ‖Fb X ξ γ N‖ ≤ ∑ a : Tuple893 X, if av a ∣ N then (1 : ℝ) else 0 := by
  classical
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  split_ifs
  · rw [norm_mul]
    exact (mul_le_mul (hξ _) (hγ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · simp

end ProgressionProof893

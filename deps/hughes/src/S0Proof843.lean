import MajFoldPlan

/-! Port of n13 into the frozen n27 statement, the paper lines 1041, 1081.
The shared s0Part is used directly, with no local replacement definition. -/
namespace S0Gate843
open ArcsFold.ArcsMJ

lemma filt_pos (q : ℕ) (f : ℕ →₀ ℕ) (p : ℕ) (h : p ∣ q) :
    (f.filter (fun p : ℕ => p ∣ q)) p = f p := by
  rw [Finsupp.filter_apply, ite_eq_left h]

lemma filt_neg (q : ℕ) (f : ℕ →₀ ℕ) (p : ℕ) (h : ¬ p ∣ q) :
    (f.filter (fun p : ℕ => p ∣ q)) p = 0 := by
  rw [Finsupp.filter_apply, ite_eq_right h]

lemma s0Part_eq_prod (q : ℕ) (n : ℕ) :
    s0Part q n = (n.factorization.filter (fun p : ℕ => p ∣ q)).prod (fun p k => p ^ k) := by
  unfold s0Part Finsupp.prod
  rw [Finsupp.support_filter, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  simp only [filt_pos q _ p (Finset.mem_filter.mp hp).2]

lemma s0Part_factorization (q : ℕ) (n : ℕ) :
    (s0Part q n).factorization = n.factorization.filter (fun p : ℕ => p ∣ q) := by
  rw [s0Part_eq_prod]
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma s0Part_ne_zero (q : ℕ) (n : ℕ) : s0Part q n ≠ 0 := by
  unfold s0Part
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

lemma s0Part_dvd (q : ℕ) (n : ℕ) : s0Part q n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (s0Part_ne_zero q n) hn.ne', s0Part_factorization]
  intro p
  by_cases h : p ∣ q
  · rw [filt_pos q _ p h]
  · rw [filt_neg q _ p h]; exact Nat.zero_le _

lemma s0Part_smooth (q n : ℕ) (p : ℕ) (hp : p ∈ (s0Part q n).primeFactors) : p ∣ q := by
  have h0 : (s0Part q n).factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp)
      (s0Part_ne_zero q n)).mp (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [s0Part_factorization] at h0
  by_contra h
  exact h0 (filt_neg q _ p h)

lemma s0Part_rough (q n : ℕ) (hn : n ≠ 0) : Nat.Coprime (n / s0Part q n) q := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpq
  have hr0 : n / s0Part q n ≠ 0 := by
    intro hz
    have hprod := Nat.mul_div_cancel' (s0Part_dvd q n)
    rw [hz, mul_zero] at hprod
    exact hn hprod.symm
  have hfac : (n / s0Part q n).factorization p = 0 := by
    rw [Nat.factorization_div (s0Part_dvd q n), s0Part_factorization,
      Finsupp.coe_tsub, Pi.sub_apply, filt_pos q _ p hpq, Nat.sub_self]
  have := (Nat.Prime.dvd_iff_one_le_factorization hp hr0).mp hpn
  omega

lemma s0Part_split (q a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, p ∣ q) (hB : Nat.Coprime b q) :
    s0Part q (a * b) = a := by
  apply Nat.eq_of_factorization_eq (s0Part_ne_zero q _) ha
  intro p
  rw [s0Part_factorization, Nat.factorization_mul ha hb]
  by_cases h : p ∣ q
  · rw [filt_pos q _ p h, Finsupp.add_apply]
    have hz : b.factorization p = 0 := by
      by_contra hne
      have hm : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      have hc : Nat.Coprime p q := hB.of_dvd_left (Nat.dvd_of_mem_primeFactors hm)
      exact (Nat.prime_of_mem_primeFactors hm).coprime_iff_not_dvd.mp hc h
    omega
  · rw [filt_neg q _ p h]
    by_contra hne
    have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
    exact h (hA p hm)

theorem unique_split (q m : ℕ) (_hq : 1 ≤ q) (hm : 1 ≤ m) :
    ∃! s : ℕ, 1 ≤ s ∧ s ∣ m ∧ (∀ p ∈ s.primeFactors, p ∣ q) ∧ Nat.Coprime (m / s) q := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨s0Part q m, ⟨Nat.one_le_iff_ne_zero.mpr (s0Part_ne_zero q m),
    s0Part_dvd q m, s0Part_smooth q m, s0Part_rough q m hm0⟩, ?_⟩
  intro s hs
  have hs0 : s ≠ 0 := by omega
  have hr0 : m / s ≠ 0 := by
    intro hz
    have hprod := Nat.mul_div_cancel' hs.2.1
    rw [hz, mul_zero] at hprod
    omega
  have hx := s0Part_split q s (m / s) hs0 hr0 hs.2.2.1 hs.2.2.2
  rw [Nat.mul_div_cancel' hs.2.1] at hx
  exact hx.symm

theorem pin_6_20 : s0Part 6 20 = 4 := by
  change s0Part 6 (4 * 5) = 4
  refine s0Part_split 6 4 5 (by norm_num) (by norm_num) ?_ (by norm_num)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hd2 : p ∣ 2 := hprime.dvd_of_dvd_pow (show p ∣ 2^2 from hdvd)
  have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hd2
  subst p
  norm_num

theorem pin_6_35 : s0Part 6 35 = 1 := by
  change s0Part 6 (1 * 35) = 1
  apply s0Part_split <;> norm_num


noncomputable def weight : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_inv_rev, mul_comm]

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := inv_nonneg.mpr (Real.sqrt_nonneg _)
lemma weight_rpow (n : ℕ) : weight n = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  simp only [weight, MonoidHom.coe_mk, OneHom.coe_mk, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]

lemma prime_sqrt_bounds {p : ℕ} (hp : p.Prime) :
    4 / 3 ≤ Real.sqrt p ∧ 0 < Real.sqrt p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := Real.sq_sqrt (Nat.cast_nonneg p)
  have hn := Real.sqrt_nonneg (p : ℝ)
  constructor <;> nlinarith

lemma weight_prime_lt {p : ℕ} (hp : p.Prime) : ‖weight p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)]
  change (Real.sqrt p)⁻¹ < 1
  exact (inv_lt_one₀ (prime_sqrt_bounds hp).2).mpr (by linarith [(prime_sqrt_bounds hp).1])

lemma factor_le_four {p : ℕ} (hp : p.Prime) : (1 - weight p)⁻¹ ≤ 4 := by
  have hs := prime_sqrt_bounds hp
  have hw : weight p ≤ 3 / 4 := by
    change (Real.sqrt p)⁻¹ ≤ 3 / 4
    rw [inv_eq_one_div, div_le_iff₀ hs.2]
    linarith [hs.1]
  have hpos : 0 < 1 - weight p := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  linarith

lemma series (q : ℕ) :
    Summable (fun n : Nat.factoredNumbers q.primeFactors => weight n) ∧
    (∑' n : Nat.factoredNumbers q.primeFactors, weight n) =
      ∏ p ∈ q.primeFactors, (1 - weight p)⁻¹ := by
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight) (fun {_} hp => weight_prime_lt hp) q.primeFactors
  have hf : q.primeFactors.filter Nat.Prime = q.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  rw [hf] at h
  exact ⟨h.1.of_norm, h.2.tsum_eq⟩

theorem series_bound (q : ℕ) (hq : 1 ≤ q) :
    Summable (fun n : Nat.factoredNumbers q.primeFactors => (n.val : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∑' n : Nat.factoredNumbers q.primeFactors, (n.val : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (q : ℝ)^2 := by
  simp_rw [← weight_rpow]
  refine ⟨(series q).1, ?_⟩
  rw [(series q).2]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ)^2 := by
      apply Finset.prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        have h := weight_prime_lt (Nat.prime_of_mem_primeFactors hp)
        rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)] at h
        linarith
      · intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
        exact (factor_le_four hprime).trans (by nlinarith)
    _ = (∏ p ∈ q.primeFactors, (p : ℝ))^2 := (Finset.prod_pow _ _ _)
    _ ≤ (q : ℝ)^2 := by
      have hle : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
      have hnn : 0 ≤ ∏ p ∈ q.primeFactors, (p : ℝ) :=
        Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      nlinarith
theorem finite_bound (q : ℕ) (hq : 1 ≤ q)
    (S : Finset (Nat.factoredNumbers q.primeFactors)) :
    (∑ n ∈ S, (n.val : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (q : ℝ)^2 := by
  exact (Summable.sum_le_tsum S
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n.val) _)
    (series_bound q hq).1).trans (series_bound q hq).2

theorem factored_iff (q n : ℕ) (hq : 1 ≤ q) :
    n ∈ Nat.factoredNumbers q.primeFactors ↔
      1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∣ q := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  constructor
  · intro h
    exact ⟨Nat.one_le_iff_ne_zero.mpr h.1, fun p hp => Nat.dvd_of_mem_primeFactors (h.2 hp)⟩
  · intro h
    refine ⟨Nat.one_le_iff_ne_zero.mp h.1, fun p hp => ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h.2 p hp, by omega⟩


/-- The arithmetic split in fact holds even at q = 0. -/
lemma split_properties (q m : ℕ) (hm : 1 ≤ m) :
    1 ≤ s0Part q m ∧ s0Part q m ∣ m ∧
      (∀ p ∈ (s0Part q m).primeFactors, p ∣ q) ∧
      Nat.Coprime (m / s0Part q m) q ∧ 1 ≤ m / s0Part q m ∧
      s0Part q m * (m / s0Part q m) = m ∧
      ∀ d : ℕ, 1 ≤ d → d ∣ m → (∀ p ∈ d.primeFactors, p ∣ q) →
        Nat.Coprime (m / d) q → d = s0Part q m := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hmul := Nat.mul_div_cancel' (s0Part_dvd q m)
  have hquot : 1 ≤ m / s0Part q m := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    rw [hz, mul_zero] at hmul
    exact hm0 hmul.symm
  refine ⟨Nat.one_le_iff_ne_zero.mpr (s0Part_ne_zero q m),
    s0Part_dvd q m, s0Part_smooth q m, s0Part_rough q m hm0, hquot, hmul, ?_⟩
  intro d hd hdiv hsup hcop
  have hquot0 : m / d ≠ 0 := by
    intro hz
    have hh := Nat.mul_div_cancel' hdiv
    rw [hz, mul_zero] at hh
    exact hm0 hh.symm
  have hh := s0Part_split q d (m / d) (Nat.one_le_iff_ne_zero.mp hd) hquot0 hsup hcop
  rw [Nat.mul_div_cancel' hdiv] at hh
  exact hh.symm

lemma series_supported (q : ℕ) (hq : 1 ≤ q) :
    Summable (fun d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} =>
      (Real.sqrt (d.val : ℝ))⁻¹) ∧
    (∑' d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q},
      (Real.sqrt (d.val : ℝ))⁻¹) =
      ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  have heq : Nat.factoredNumbers q.primeFactors =
      {d : ℕ | 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} := by
    ext d
    exact factored_iff q d hq
  have hs := series q
  rw [heq] at hs
  exact hs

lemma finite_partial (q B : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
      (Real.sqrt (d : ℝ))⁻¹) ≤
      ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  classical
  let S := (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q)
  let P : ℕ → Prop := fun d => 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q
  have hS : ∀ d ∈ S, P d := by
    intro d hd
    have h := Finset.mem_filter.mp hd
    exact ⟨(Finset.mem_Icc.mp h.1).1, h.2⟩
  calc
    _ = ∑ d ∈ S.subtype P, (Real.sqrt (d.val : ℝ))⁻¹ :=
      (Finset.sum_subtype_of_mem (fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) hS).symm
    _ ≤ ∑' d : {d : ℕ // P d}, (Real.sqrt (d.val : ℝ))⁻¹ :=
      Summable.sum_le_tsum (S.subtype P)
        (fun d _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) (series_supported q hq).1
    _ = _ := (series_supported q hq).2

lemma euler_le_four (q : ℕ) :
    (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ≤
      (4 : ℝ) ^ q.primeFactors.card := by
  calc
    _ ≤ ∏ _p ∈ q.primeFactors, (4 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        have h := weight_prime_lt (Nat.prime_of_mem_primeFactors hp)
        rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)] at h
        change 0 ≤ 1 - weight p
        linarith
      · intro p hp
        exact factor_le_four (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp

lemma four_le_square (q : ℕ) (hq : 1 ≤ q) :
    (4 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) ^ (2 : ℕ) := by
  calc
    _ = ∏ _p ∈ q.primeFactors, (4 : ℝ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ (2 : ℕ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        norm_num
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        nlinarith
    _ = (∏ p ∈ q.primeFactors, (p : ℝ)) ^ (2 : ℕ) := Finset.prod_pow _ _ _
    _ ≤ (q : ℝ) ^ (2 : ℕ) := by
      have hle : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
      have hnn : 0 ≤ ∏ p ∈ q.primeFactors, (p : ℝ) :=
        Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      nlinarith

/-- The exact frozen, independently audited statement of n27. -/
theorem main : ArcsFold.ArcsMJ.S0Split := by
  intro q hq
  exact ⟨fun m hm => split_properties q m hm, (series_supported q hq).1,
    (series_supported q hq).2, fun B => finite_partial q B hq,
    euler_le_four q, four_le_square q hq⟩

end S0Gate843

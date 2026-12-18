import CofTIIArith

namespace F982Arith

open Dirty EngineEnd ArcsAL Finset CofTII

/-! ## DefPins -/

theorem defPins : DefPins := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ
    refine ⟨?_, ?_, ?_⟩ <;> simp [Gam]
  · intro f
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [dmask]
  · intro g0
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [Gs]
  · norm_num [gM]
  · unfold gq
    simp [hl]
  · intro x κ G; exact ⟨rfl, rfl⟩
  · intro x κ H
    refine ⟨?_, rfl⟩
    simp [Bcf, CofPlan.eR, CofPlan.eU]

/-! ## sPart facts -/

theorem sPart_eq_prod_superset (Z : ℝ) (m : ℕ) (S : Finset ℕ) (hS : m.primeFactors ⊆ S) :
    sPart Z m = ∏ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ m.factorization p := by
  unfold sPart
  apply Finset.prod_subset (Finset.filter_subset_filter _ hS)
  intro p hpS hpm
  have hp : p ∉ m.primeFactors := by
    intro h; exact hpm (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hpS).2⟩)
  have h0 : m.factorization p = 0 := by
    by_contra hne
    have hmem : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization] at hmem
    exact hp hmem
  rw [h0, pow_zero]

theorem sPart_mul (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sPart Z (a * b) = sPart Z a * sPart Z b := by
  have hS : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha hb
  rw [sPart_eq_prod_superset Z a ((a * b).primeFactors) (by rw [hS]; exact Finset.subset_union_left),
    sPart_eq_prod_superset Z b ((a * b).primeFactors) (by rw [hS]; exact Finset.subset_union_right)]
  unfold sPart
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]

theorem sPart_dvd (Z : ℝ) (n : ℕ) : sPart Z n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  · have h := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    unfold sPart
    conv_rhs => rw [← h]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem sPart_self_of_le (Z : ℝ) (n : ℕ) (hn : 1 ≤ n) (hZ : (n : ℝ) ≤ Z) : sPart Z n = n := by
  have h := Nat.prod_factorization_pow_eq_self (show n ≠ 0 by omega)
  rw [Finsupp.prod, Nat.support_factorization] at h
  unfold sPart
  rw [Finset.filter_true_of_mem]
  · exact h
  · intro p hp
    have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact le_trans (by exact_mod_cast hpn) hZ

theorem rPart_dvd (Z : ℝ) (n : ℕ) : rPart Z n ∣ n := by
  unfold rPart
  exact Nat.div_dvd_of_dvd (sPart_dvd Z n)

/-! ## SmoothMultiplier -/

theorem smoothMultiplier : SmoothMultiplier := by
  intro Z fa n hfa hn hs
  have hfa0 : fa ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have h1 : sPart Z (fa * n) = fa * sPart Z n := by rw [sPart_mul Z fa n hfa0 hn0, hs]
  refine ⟨h1, ?_⟩
  unfold rPart
  rw [h1, Nat.mul_div_mul_left _ _ (by omega : 0 < fa)]

/-! ## EventualSmooth -/

theorem eventualSmooth : EventualSmooth := by
  intro κ fa hκ hfa
  have h1 : (0:ℝ) < 1 - κ := by linarith
  have hT : Filter.Tendsto (fun x : ℝ => Real.log x ^ (1 - κ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1).comp Real.tendsto_log_atTop
  have hev := (hT.eventually_ge_atTop (Real.log fa)).and (Filter.eventually_ge_atTop (Real.exp 1))
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨hlog, hexp⟩ := hx0 x hx
  have hfapos : (0:ℝ) < fa := by exact_mod_cast hfa
  have hZ : (fa:ℝ) ≤ Rough.Zc x κ := by
    unfold Rough.Zc
    calc (fa:ℝ) = Real.exp (Real.log fa) := (Real.exp_log hfapos).symm
      _ ≤ Real.exp (Real.log x ^ (1 - κ)) := Real.exp_le_exp.mpr hlog
  exact ⟨hexp, hZ, sPart_self_of_le _ fa hfa hZ⟩

/-! ## CoefSupport -/

theorem eU_zero (U : ℝ) : CofPlan.eU U 0 = 0 := by
  simp [CofPlan.eU]

theorem coefSupport : CoefSupport := by
  intro hRI x κ H fa g0
  constructor
  · intro m hm
    unfold aZ Acf at hm
    have hG : Gs x fa g0 (sPart (Rough.Zc x κ) m.toNat) ≠ 0 := left_ne_zero_of_mul hm
    have hB : CofPlan.bU x κ (rPart (Rough.Zc x κ) m.toNat) ≠ 0 := by
      intro h; apply hm; rw [h]; simp
    unfold CofPlan.bU CofPlan.muGt at hB
    have hU : x ^ (1/5:ℝ) < (rPart (Rough.Zc x κ) m.toNat : ℝ) := by
      by_contra hc; apply hB; rw [if_neg hc]; simp
    have hr0 : rPart (Rough.Zc x κ) m.toNat ≠ 0 := by
      intro h0; apply hB; rw [h0]; simp [CofPlan.mu]
    have hr : rPart (Rough.Zc x κ) m.toNat ≤ m.toNat := Nat.div_le_self _ _
    have hm0 : 0 < m.toNat := by omega
    have hmz : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hmr : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hmz
    refine ⟨?_, ?_⟩
    · rw [← hmr]
      exact lt_of_lt_of_le hU (by exact_mod_cast hr)
    · unfold Gs at hG
      have hc : fa ∣ sPart (Rough.Zc x κ) m.toNat ∧
          ((sPart (Rough.Zc x κ) m.toNat / fa : ℕ) : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
        by_contra hc; exact hG (if_neg hc)
      exact dvd_trans hc.1 (sPart_dvd _ _)
  · intro k hk
    unfold bZ Bcf at hk
    have hE : CofPlan.eR x κ k.toNat ≠ 0 := by
      intro h; apply hk; rw [h]; simp
    unfold CofPlan.eR at hE
    have hEU : CofPlan.eU (x ^ (1/5:ℝ)) k.toNat ≠ 0 := left_ne_zero_of_mul hE
    have hk0 : k.toNat ≠ 0 := by
      intro h0; apply hEU; rw [h0]; exact eU_zero _
    have hk1 : 1 ≤ k.toNat := by omega
    have hlt : x ^ (1/5:ℝ) < (k.toNat : ℝ) := by
      by_contra hc
      exact hEU (hRI.2.1 _ _ hk1 (not_lt.mp hc))
    have hkz : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hkr : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkz
    rw [← hkr]; exact hlt

/-! ## DivisorTail -/

theorem abs_mu_le (n : ℕ) : |CofPlan.mu n| ≤ 1 := by
  unfold CofPlan.mu
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  exact_mod_cast h

theorem abs_RZ_le (Z : ℝ) (d : ℕ) : |ArcsMS.RZ Z d| ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> simp

theorem abs_bU_le (x κ : ℝ) (d : ℕ) : |CofPlan.bU x κ d| ≤ 1 := by
  unfold CofPlan.bU CofPlan.muGt
  rw [abs_mul]
  have h2 := abs_RZ_le (Rough.Zc x κ) d
  have h1 : |(if x ^ (1 / 5 : ℝ) < (d : ℝ) then CofPlan.mu d else 0)| ≤ 1 := by
    split_ifs
    · exact abs_mu_le d
    · simp
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem abs_eR_le (hRI : CofPlan.RoughIdentity) (x κ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    |CofPlan.eR x κ k| ≤ (k.divisors.card : ℝ) := by
  unfold CofPlan.eR
  rw [abs_mul]
  have h1 := hRI.2.2 (x ^ (1 / 5 : ℝ)) k hk
  have h2 := abs_RZ_le (Rough.Zc x κ) k
  calc _ ≤ (k.divisors.card : ℝ) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem card_divisors_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    a.divisors.card ≤ b.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hb h)

theorem divisorTail : DivisorTail := by
  intro hRI x κ H g0 n hH hn hg0
  set Z := Rough.Zc x κ with hZ
  set r := rPart Z n with hr
  have hrn : r ∣ n := rPart_dvd Z n
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0] at hrn; exact (by omega : n ≠ 0) (Nat.eq_zero_of_zero_dvd hrn)
  have hτ : ∀ d ∈ r.divisors, 1 ≤ r / d ∧ ((r / d).divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    intro d hd
    have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdr) hd0, ?_⟩
    have hq : r / d ∣ n := dvd_trans (Nat.div_dvd_of_dvd hdr) hrn
    exact_mod_cast card_divisors_le_of_dvd (by omega) hq
  -- the real difference
  set D : ℝ := CofPlan.conv (CofPlan.bU x κ) (CofPlan.eR x κ) r -
      ∑ d ∈ r.divisors, (if (((r / d).divisors.card : ℕ) : ℝ) ≤ H then
        CofPlan.bU x κ d * CofPlan.eR x κ (r / d) else 0) with hD
  have hDeq : D = ∑ d ∈ r.divisors, (if (((r / d).divisors.card : ℕ) : ℝ) ≤ H then 0 else
        CofPlan.bU x κ d * CofPlan.eR x κ (r / d)) := by
    rw [hD]; unfold CofPlan.conv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs <;> ring
  have hNn : (0:ℝ) ≤ (n.divisors.card : ℝ) := by positivity
  have hDle : |D| ≤ ((n.divisors.card : ℕ) : ℝ) ^ 3 / H := by
    rw [hDeq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ d ∈ r.divisors,
        |(if (((r / d).divisors.card : ℕ) : ℝ) ≤ H then 0 else
          CofPlan.bU x κ d * CofPlan.eR x κ (r / d))| ≤ ((n.divisors.card : ℕ) : ℝ) ^ 2 / H := by
      intro d hd
      obtain ⟨hq1, hqn⟩ := hτ d hd
      split_ifs with hc
      · simp only [abs_zero]; positivity
      · replace hc := not_le.mp hc
        rw [abs_mul]
        have hb := abs_bU_le x κ d
        have he := abs_eR_le hRI x κ (r / d) hq1
        have hpos : (0:ℝ) ≤ ((r / d).divisors.card : ℝ) := by positivity
        calc |CofPlan.bU x κ d| * |CofPlan.eR x κ (r / d)|
            ≤ 1 * ((r / d).divisors.card : ℝ) := mul_le_mul hb he (abs_nonneg _) zero_le_one
          _ = ((r / d).divisors.card : ℝ) := one_mul _
          _ ≤ ((r / d).divisors.card : ℝ) * ((r / d).divisors.card : ℝ) / H := by
              rw [le_div_iff₀ hH]
              exact mul_le_mul_of_nonneg_left hc.le hpos
          _ ≤ ((n.divisors.card : ℕ) : ℝ) ^ 2 / H := by
              apply div_le_div_of_nonneg_right _ hH.le
              rw [sq]
              exact mul_le_mul hqn hqn hpos hNn
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hrc : (r.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast card_divisors_le_of_dvd (by omega) hrn
    have hsq : (0:ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) ^ 2 / H := by positivity
    calc (r.divisors.card : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ 2 / H)
        ≤ (n.divisors.card : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ 2 / H) :=
          mul_le_mul_of_nonneg_right hrc hsq
      _ = ((n.divisors.card : ℕ) : ℝ) ^ 3 / H := by ring
  -- reduce the complex statement to D
  unfold CofPlan.c3 c3H
  rw [← hZ, ← hr]
  split_ifs with hs
  · have hcalc : g0 (sPart Z n) * ((CofPlan.conv (CofPlan.bU x κ) (CofPlan.eR x κ) r : ℝ) : ℂ) -
        g0 (sPart Z n) * ((∑ d ∈ r.divisors, (if (((r / d).divisors.card : ℕ) : ℝ) ≤ H then
          CofPlan.bU x κ d * CofPlan.eR x κ (r / d) else 0) : ℝ) : ℂ) =
        g0 (sPart Z n) * ((D : ℝ) : ℂ) := by
      rw [hD]; push_cast; ring
    rw [hcalc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖g0 (sPart Z n)‖ * |D| ≤ 1 * |D| :=
          mul_le_mul_of_nonneg_right (hg0 _) (abs_nonneg _)
      _ = |D| := one_mul _
      _ ≤ _ := hDle
  · simp only [sub_zero, norm_zero]; positivity

end F982Arith

import TypeIPieces972
import CofPins

/-! Proof of the frozen statement CofTypeI959.Coefficients (node n117), from the three
 closed frozen pins CofPins.SRPart (n62), CofPins.SRRough (n90), CofPins.SRUnique (n92),
 taken as hypotheses in that order. Consolidated from local n102 modules
 (CoefficientBound959 .. CoefficientsExact959). Fresh namespace; no frozen definition
 is restated. -/
noncomputable section
open Classical Finset ArcsAL CofTypeI959
namespace Gate981Coef

-- from CoefficientBound959.lean (n102)
theorem tau_two_card_direct (n : ℕ) : TypeI.tau 2 n = n.divisors.card := by
  unfold TypeI.tau
  rw [show (2 : ℕ) = 1 + 1 from rfl, pow_succ, pow_one,
    ArithmeticFunction.mul_zeta_apply]
  calc
    _ = ∑ d ∈ n.divisors, (1 : ℕ) := by
      apply sum_congr rfl
      intro d hd
      exact ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'
    _ = _ := by simp

theorem mu_complex_norm (n : ℕ) : ‖(CofPlan.mu n : ℂ)‖ ≤ 1 := by
  simp only [CofPlan.mu, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem aU_norm (x κ : ℝ) (n : ℕ) : ‖(CofPlan.aU x κ n : ℂ)‖ ≤ 1 := by
  have hμ : |CofPlan.mu n| ≤ 1 := by
    unfold CofPlan.mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  unfold CofPlan.aU CofPlan.muLe ArcsMS.RZ
  split_ifs <;> simp_all

theorem H_norm (Z E : ℝ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (t : ℕ) :
    ‖H Z E g t‖ ≤ (t.divisors.card : ℝ) := by
  unfold H
  calc
    _ ≤ ∑ s ∈ t.divisors, ‖if smooth Z s ∧ (s : ℝ) ≤ E ∧ smooth Z (t / s) ∧ (t / s : ℕ) ≤ E then
        g s * (CofPlan.mu (t / s) : ℂ) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ t.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro s _
      split_ifs
      · rw [norm_mul]
        exact (mul_le_mul (hg s) (mu_complex_norm _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      · simp
    _ = _ := by simp

theorem J_norm (x κ : ℝ) (v : ℕ) : ‖J x κ v‖ ≤ (v.divisors.card : ℝ) := by
  unfold J CofPlan.conv
  push_cast
  calc
    _ ≤ ∑ d ∈ v.divisors, ‖(CofPlan.aU x κ d : ℂ) * (CofPlan.aU x κ (v / d) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ v.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d _
      rw [norm_mul]
      exact (mul_le_mul (aU_norm x κ d) (aU_norm x κ (v / d)) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by simp

theorem W_norm (hpart : CofPins.SRPart) (x κ : ℝ) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (y : ℕ) : ‖W x κ g y‖ ≤ (y.divisors.card : ℝ) := by
  by_cases hy : y = 0
  · simp [W, hy]
  rw [W, ite_eq_right hy, norm_mul]
  have h := hpart (Rough.Zc x κ) y
  calc
    _ ≤ ((sPart (Rough.Zc x κ) y).divisors.card : ℝ) *
        ((rPart (Rough.Zc x κ) y).divisors.card : ℝ) :=
      mul_le_mul (H_norm _ _ g hg _) (J_norm x κ _) (norm_nonneg _) (by positivity)
    _ = (y.divisors.card : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.Coprime.card_divisors_mul h.2, h.1]

/-- This is the complete sharp pointwise majorant used in the weighted truncation. -/
theorem truncated_norm (hpart : CofPins.SRPart) (x κ : ℝ) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (n : ℕ) :
    ‖truncated x κ g n‖ ≤ (TypeI.tau 3 n : ℝ) := by
  unfold truncated
  calc
    _ ≤ ∑ y ∈ n.divisors, ‖W x κ g y‖ := norm_sum_le _ _
    _ ≤ ∑ y ∈ n.divisors, (y.divisors.card : ℝ) := sum_le_sum (fun y _ => W_norm hpart x κ g hg y)
    _ = (TypeI.tau 3 n : ℝ) := by
      simp only [← tau_two_card_direct]
      have hs : TypeI.tau 3 n = ∑ d ∈ n.divisors, TypeI.tau 2 d := by
        unfold TypeI.tau
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, ArithmeticFunction.mul_zeta_apply]
      exact_mod_cast hs.symm

-- from CoefficientSupport959.lean (n102)
theorem H_support (Z E : ℝ) (g : ℕ → ℂ) (t : ℕ) (h : H Z E g t ≠ 0) :
    (t : ℝ) ≤ E ^ 2 := by
  unfold H at h
  obtain ⟨s, hs, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hcond : smooth Z s ∧ (s : ℝ) ≤ E ∧ smooth Z (t / s) ∧ (t / s : ℕ) ≤ E := by
    by_contra hh
    simp [hh] at hn
  have hst : s ∣ t := (Nat.mem_divisors.mp hs).1
  have he0 : 0 ≤ E := (Nat.cast_nonneg s).trans hcond.2.1
  have hp : (t : ℝ) = (s : ℝ) * (t / s : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' hst).symm
  rw [hp]
  exact (mul_le_mul hcond.2.1 hcond.2.2.2 (Nat.cast_nonneg _) he0).trans_eq (pow_two E).symm

theorem aU_support (x κ : ℝ) (d : ℕ) (h : CofPlan.aU x κ d ≠ 0) :
    (d : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
  unfold CofPlan.aU CofPlan.muLe at h
  split_ifs at h with hd
  · exact hd
  · simp at h

theorem J_support (x κ : ℝ) (v : ℕ) (h : J x κ v ≠ 0) :
    (v : ℝ) ≤ (x ^ (1 / 5 : ℝ)) ^ 2 := by
  have hreal : CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ) v ≠ 0 := by
    intro hz
    exact h (by simp [J, hz])
  unfold CofPlan.conv at hreal
  obtain ⟨d, hd, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hreal
  have h1 : CofPlan.aU x κ d ≠ 0 := (mul_ne_zero_iff.mp hn).1
  have h2 : CofPlan.aU x κ (v / d) ≠ 0 := (mul_ne_zero_iff.mp hn).2
  have hdU := aU_support x κ d h1
  have heU := aU_support x κ (v / d) h2
  have hU : 0 ≤ x ^ (1 / 5 : ℝ) := (Nat.cast_nonneg d).trans hdU
  have heq : (v : ℝ) = (d : ℝ) * (v / d : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
  rw [heq]
  exact (mul_le_mul hdU heU (Nat.cast_nonneg _) hU).trans_eq (pow_two _).symm

theorem W_support (hpart : CofPins.SRPart) (x κ : ℝ) (g : ℕ → ℂ)
    (hx : 1 ≤ x) (y : ℕ) (hy : W x κ g y ≠ 0) :
    1 ≤ y ∧ (y : ℝ) ≤ x ^ (21 / 50 : ℝ) := by
  have hy0 : y ≠ 0 := by intro hz; simp [W, hz] at hy
  refine ⟨by omega, ?_⟩
  rw [W, ite_eq_right hy0] at hy
  have hH := H_support (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) g _ (mul_ne_zero_iff.mp hy).1
  have hJ := J_support x κ _ (mul_ne_zero_iff.mp hy).2
  have hx0 : 0 < x := by linarith
  have hp := (hpart (Rough.Zc x κ) y).1
  have hpr : (y : ℝ) = (sPart (Rough.Zc x κ) y : ℝ) * (rPart (Rough.Zc x κ) y : ℝ) := by
    exact_mod_cast hp.symm
  rw [hpr]
  calc
    _ ≤ (x ^ (1 / 100 : ℝ)) ^ 2 * (x ^ (1 / 5 : ℝ)) ^ 2 :=
      mul_le_mul hH hJ (Nat.cast_nonneg _) (sq_nonneg _)
    _ = x ^ (21 / 50 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      norm_num

-- from DivisorSeparation959.lean (n102)
/-- Exact separation of the divisors of a coprime product, including zero factors. -/
theorem divisor_separation (a b : ℕ) (hab : Nat.Coprime a b) (F : ℕ → ℂ) :
    (∑ y ∈ (a * b).divisors, F y) = ∑ u ∈ a.divisors, ∑ v ∈ b.divisors, F (u * v) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  symm
  rw [← Finset.sum_product' ]
  apply Finset.sum_bij (fun p _ => p.1 * p.2)
  · intro p hp
    have hmem := mem_product.mp hp
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hmem.1).1
      (Nat.mem_divisors.mp hmem.2).1, mul_ne_zero ha hb⟩
  · intro p hp q hq hpq
    have hpm := mem_product.mp hp
    have hqm := mem_product.mp hq
    have hpa : Nat.gcd (p.1 * p.2) a = p.1 := by
      rw [Nat.mul_comm p.1 p.2]
      exact Nat.gcd_mul_of_coprime_of_dvd (hab.symm.of_dvd_left (Nat.mem_divisors.mp hpm.2).1)
        (Nat.mem_divisors.mp hpm.1).1
    have hqa : Nat.gcd (q.1 * q.2) a = q.1 := by
      rw [Nat.mul_comm q.1 q.2]
      exact Nat.gcd_mul_of_coprime_of_dvd (hab.symm.of_dvd_left (Nat.mem_divisors.mp hqm.2).1)
        (Nat.mem_divisors.mp hqm.1).1
    have hpb : Nat.gcd (p.1 * p.2) b = p.2 :=
      Nat.gcd_mul_of_coprime_of_dvd (hab.of_dvd_left (Nat.mem_divisors.mp hpm.1).1)
        (Nat.mem_divisors.mp hpm.2).1
    have hqb : Nat.gcd (q.1 * q.2) b = q.2 :=
      Nat.gcd_mul_of_coprime_of_dvd (hab.of_dvd_left (Nat.mem_divisors.mp hqm.1).1)
        (Nat.mem_divisors.mp hqm.2).1
    apply Prod.ext
    · simpa [hpa, hqa] using congrArg (fun n => Nat.gcd n a) hpq
    · simpa [hpb, hqb] using congrArg (fun n => Nat.gcd n b) hpq
  · intro y hy
    refine ⟨(Nat.gcd y a, Nat.gcd y b), mem_product.mpr ?_, ?_⟩
    · exact ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, ha⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hb⟩⟩
    · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr (Nat.mem_divisors.mp hy).1
  · intro p hp
    rfl

/-- The structural coefficient separation before the Mobius cancellation in H. -/
theorem truncated_factorization (hpart : CofPins.SRPart) (hrough : CofPins.SRRough)
    (hunique : CofPins.SRUnique) (x κ : ℝ) (g : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    truncated x κ g n =
      (∑ u ∈ (sPart (Rough.Zc x κ) n).divisors,
        H (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) g u) *
      (∑ v ∈ (rPart (Rough.Zc x κ) n).divisors, J x κ v) := by
  let Z := Rough.Zc x κ
  let a := sPart Z n
  let b := rPart Z n
  have hp : a * b = n := (hpart Z n).1
  have hc : Nat.Coprime a b := (hpart Z n).2
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at hp; omega
  have hb0 : b ≠ 0 := by intro hz; simp [hz] at hp; omega
  change (∑ y ∈ n.divisors, W x κ g y) =
    (∑ u ∈ a.divisors, H Z (x ^ (1 / 100 : ℝ)) g u) * (∑ v ∈ b.divisors, J x κ v)
  rw [← hp, divisor_separation a b hc, Finset.sum_mul_sum]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have hua : u ∣ a := (Nat.mem_divisors.mp hu).1
  have hvb : v ∣ b := (Nat.mem_divisors.mp hv).1
  have hparts : sPart Z (u * v) = u ∧ rPart Z (u * v) = v := by
    apply hunique Z u v
    · intro p hpp hpu
      exact (hrough Z n p hn hpp).1 (dvd_trans hpu hua)
    · intro p hpp hpv
      exact (hrough Z n p hn hpp).2 (dvd_trans hpv hvb)
  have hu0 : u ≠ 0 := by intro hz; apply ha0; simpa [hz] using hua
  have hv0 : v ≠ 0 := by intro hz; apply hb0; simpa [hz] using hvb
  dsimp [Z] at hparts ⊢
  simp only [W, ite_eq_right (mul_ne_zero hu0 hv0), hparts.1, hparts.2]

-- from SmoothCancellation959.lean (n102)
noncomputable def arithmetic (g : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else g n, by simp⟩

theorem smooth_divisor (hr : CofPins.SRRough) (hu : CofPins.SRUnique)
    (Z : ℝ) (n d : ℕ) (hs : smooth Z n) (hd : d ∣ n) : smooth Z d := by
  have hn0 : n ≠ 0 := by have := hs.1; omega
  have hd0 : d ≠ 0 := by intro hz; apply hn0; simpa [hz] using hd
  refine ⟨by omega, ?_⟩
  have h := hu Z d 1 (fun p hp hpd => (hr Z n p hs.1 hp).1 ?_) (fun p hp hpd => ?_)
  · simpa using h.1
  · rw [hs.2]
    exact dvd_trans hpd hd
  · have he : p = 1 := Nat.dvd_one.mp hpd
    exact False.elim (hp.ne_one he)

theorem H_eq_mul (hr : CofPins.SRRough) (hu : CofPins.SRUnique)
    (Z E : ℝ) (g : ℕ → ℂ) (n : ℕ) (hs : smooth Z n) (hE : (n : ℝ) ≤ E) :
    H Z E g n = (arithmetic g * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) n := by
  unfold H
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => arithmetic g a * (ArithmeticFunction.moebius : ArithmeticFunction ℂ) b)]
  apply sum_congr rfl
  intro d hd
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hevd : n / d ∣ n := Nat.div_dvd_of_dvd hdvd
  have hsD := smooth_divisor hr hu Z n d hs hdvd
  have hsE := smooth_divisor hr hu Z n (n / d) hs hevd
  have hdn : (d : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hs.1 hdvd
  have hen : ((n / d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n d
  have hD : (d : ℝ) ≤ E := hdn.trans hE
  have hE' : (n / d : ℕ) ≤ E := hen.trans hE
  rw [ite_eq_left ⟨hsD, hD, hsE, hE'⟩]
  have hd0 : d ≠ 0 := by have := hsD.1; omega
  simp [arithmetic, hd0, CofPlan.mu]

theorem H_sum (hr : CofPins.SRRough) (hu : CofPins.SRUnique)
    (Z E : ℝ) (g : ℕ → ℂ) (n : ℕ) (hs : smooth Z n) (hE : (n : ℝ) ≤ E) :
    (∑ d ∈ n.divisors, H Z E g d) = g n := by
  have heq : (∑ d ∈ n.divisors, H Z E g d) =
      ∑ d ∈ n.divisors, (arithmetic g * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) d := by
    apply sum_congr rfl
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdn : (d : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hs.1 hdvd
    exact H_eq_mul hr hu Z E g d (smooth_divisor hr hu Z n d hs hdvd) (hdn.trans hE)
  rw [heq, ← ArithmeticFunction.coe_mul_zeta_apply, mul_assoc,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  have hn0 : n ≠ 0 := by have := hs.1; omega
  simp [arithmetic, hn0]

-- from CoefficientsExact959.lean (n102)
theorem rough_divisor_indicator (hr : CofPins.SRRough) (Z : ℝ) (n d : ℕ)
    (hn : 1 ≤ n) (hd : d ∣ rPart Z n) : ArcsMS.RZ Z d = 1 := by
  unfold ArcsMS.RZ
  apply ite_eq_left
  intro p hp
  exact (hr Z n p hn (Nat.prime_of_mem_primeFactors hp)).2
    (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd)

theorem J_sum_on_rough (hr : CofPins.SRRough) (x κ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ (rPart (Rough.Zc x κ) n).divisors, J x κ d) =
      (CofPlan.conv (CofPlan.conv (CofPlan.aU x κ) (CofPlan.aU x κ))
        (ArcsMS.RZ (Rough.Zc x κ)) (rPart (Rough.Zc x κ) n) : ℂ) := by
  rw [CofPlan.conv]
  push_cast
  apply sum_congr rfl
  intro d hd
  have hR := rough_divisor_indicator hr (Rough.Zc x κ) n _ hn
    (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
  simp only [J, hR, Complex.ofReal_one, mul_one]

theorem sPart_smooth (hp : CofPins.SRPart) (hr : CofPins.SRRough) (hu : CofPins.SRUnique)
    (Z : ℝ) (n : ℕ) (hn : 1 ≤ n) : smooth Z (sPart Z n) := by
  have hs0 : sPart Z n ≠ 0 := by
    intro hz
    have h := (hp Z n).1
    rw [hz, zero_mul] at h
    omega
  refine ⟨by omega, ?_⟩
  have h := hu Z (sPart Z n) 1 (fun p hpp hpd => (hr Z n p hn hpp).1 hpd)
    (fun p hpp hpd => False.elim (hpp.ne_one (Nat.dvd_one.mp hpd)))
  simpa using h.1

theorem c2_eq_truncated (hp : CofPins.SRPart) (hr : CofPins.SRRough) (hu : CofPins.SRUnique)
    (x κ : ℝ) (g : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hgood : (sPart (Rough.Zc x κ) n : ℝ) ≤ x ^ (1 / 100 : ℝ)) :
    CofPlan.c2 x κ g n = truncated x κ g n := by
  rw [truncated_factorization hp hr hu x κ g n hn,
    H_sum hr hu (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) g _
      (sPart_smooth hp hr hu _ n hn) hgood,
    J_sum_on_rough hr x κ n hn]
  simp only [CofPlan.c2, ite_eq_left hgood]

theorem coefficients (hp : CofPins.SRPart) (hr : CofPins.SRRough) (hu : CofPins.SRUnique) :
    CofTypeI959.Coefficients := by
  intro x κ g hx hg
  refine ⟨W_norm hp x κ g hg, W_support hp x κ g hx, ?_, ?_⟩
  · intro n hn hgood
    exact c2_eq_truncated hp hr hu x κ g n hn hgood
  · intro n _
    exact truncated_norm hp x κ g hg n

end Gate981Coef

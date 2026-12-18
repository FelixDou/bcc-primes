import CofPlan
import ReduceDraft951

noncomputable section
open Finset Real ReduceProbe951
namespace ReduceCore958

/-- Finite prime Euler expansion, at an exponent below 1 but with finitely many primes. -/
theorem smooth_euler_hasSum (Z b : ℝ) (hb : b < 0) :
    HasSum (fun n : Nat.factoredNumbers (Nat.primesLE ⌊Z⌋₊) => ((n : ℕ) : ℝ) ^ b)
      (∏ p ∈ Nat.primesLE ⌊Z⌋₊, (1 - (p : ℝ) ^ b)⁻¹) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ b
  have hpow (p k : ℕ) : f (p ^ k) = ((p : ℝ) ^ b) ^ k := by
    dsimp [f]
    rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg p)]
  have hgeom (p : ℕ) (hp : p.Prime) : HasSum (fun k : ℕ => f (p ^ k))
      (1 - (p : ℝ) ^ b)⁻¹ := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simpa only [hpow] using hasSum_geometric_of_lt_one
      (Real.rpow_nonneg (Nat.cast_nonneg p) b) (Real.rpow_lt_one_of_one_lt_of_neg hp1 hb)
  have hnorm (p : ℕ) (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p ^ k)‖) := by
    have hs := (hgeom p hp).summable
    convert hs using 1
    funext k
    exact Real.norm_of_nonneg (by dsimp [f]; positivity)
  have hf1 : f 1 = 1 := by simp [f]
  have hmul {m n : ℕ} (_ : Nat.Coprime m n) : f (m * n) = f m * f n := by
    simp [f, Real.mul_rpow]
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf1
      (fun h => hmul h) (fun hp => hnorm _ hp) (Nat.primesLE ⌊Z⌋₊)).2
  have hfilter : (Nat.primesLE ⌊Z⌋₊).filter Nat.Prime = Nat.primesLE ⌊Z⌋₊ := by
    apply filter_true_of_mem
    intro p hp
    exact (Nat.mem_primesLE.mp hp).2
  rw [hfilter] at h
  convert h using 1
  apply prod_congr rfl
  intro p hp
  exact (hgeom p (Nat.mem_primesLE.mp hp).2).tsum_eq.symm


theorem smoothPart_dvd (Z : ℝ) (n : ℕ) (hn : n ≠ 0) : ArcsAL.sPart Z n ∣ n := by
  have h := Finset.prod_dvd_prod_of_subset
    (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z)) n.primeFactors
    (fun p => p ^ n.factorization p) (Finset.filter_subset _ _)
  rw [← Nat.prod_primeFactors_pow_factorization hn] at h
  exact h

theorem smoothPart_factored (Z : ℝ) (n : ℕ) :
    ArcsAL.sPart Z n ∈ Nat.factoredNumbers (Nat.primesLE ⌊Z⌋₊) := by
  rw [Nat.mem_factoredNumbers']
  intro q hq hdiv
  unfold ArcsAL.sPart at hdiv
  obtain ⟨p, hp, hpe⟩ := (hq.prime.dvd_finsetProd_iff (fun p => p ^ n.factorization p)).mp hdiv
  obtain ⟨hpf, hpZ⟩ := mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hpe)
  subst q
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpZ, hpp⟩

theorem finite_smooth_sum_le (Z b : ℝ) (hb : b < 0) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Nat.factoredNumbers (Nat.primesLE ⌊Z⌋₊)) :
    (∑ d ∈ D, (d : ℝ) ^ b) ≤ ∏ p ∈ Nat.primesLE ⌊Z⌋₊, (1 - (p : ℝ) ^ b)⁻¹ := by
  classical
  let lift : {d // d ∈ D} → Nat.factoredNumbers (Nat.primesLE ⌊Z⌋₊) :=
    fun d => ⟨d.val, hD d.val d.property⟩
  have hinj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun t : Nat.factoredNumbers (Nat.primesLE ⌊Z⌋₊) => t.val) hab
  have h := sum_le_hasSum (D.attach.image lift)
    (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg (d : ℕ)) b) (smooth_euler_hasSum Z b hb)
  rw [Finset.sum_image hinj.injOn] at h
  change (∑ d ∈ D.attach, ((d : ℕ) : ℝ) ^ b) ≤ _ at h
  rw [Finset.sum_attach (f := fun d : ℕ => (d : ℝ) ^ b)] at h
  exact h

theorem rankin_weight (E d δ : ℝ) (hE : 0 < E) (hd : E < d) (hδ : 0 ≤ δ) :
    1 / d ≤ E ^ (-δ) * d ^ (-1 + δ) := by
  have hd0 : 0 < d := hE.trans hd
  have hpow : E ^ δ ≤ d ^ δ := Real.rpow_le_rpow hE.le hd.le hδ
  have hpos : 0 < E ^ δ := Real.rpow_pos_of_pos hE _
  have hratio : 1 ≤ E ^ (-δ) * d ^ δ := by
    have h := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hpos.le)
    rw [Real.rpow_neg hE.le]
    simpa [hpos.ne', mul_comm] using h
  calc
    1 / d ≤ (E ^ (-δ) * d ^ δ) / d := div_le_div_of_nonneg_right hratio hd0.le
    _ = E ^ (-δ) * d ^ (-1 + δ) := by
      rw [Real.rpow_add hd0, Real.rpow_neg_one]
      ring

theorem rankin_raw : RankinRaw := by
  classical
  intro M Z E hZ hE
  let δ : ℝ := 1 / log Z
  let D := (Icc 1 M).filter (fun d =>
    d ∈ Nat.factoredNumbers (Nat.primesLE ⌊Z⌋₊) ∧ E < (d : ℝ))
  let V : ℕ → Finset ℕ := fun d => (Icc 1 M).filter (fun n => d ∣ n)
  have hl : 4 ≤ log Z := by simpa using Real.log_le_log (Real.exp_pos 4) hZ
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hb : -1 + δ < 0 := by
    have hd : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hl
    linarith
  have hcover : smoothBad M Z E ⊆ D.biUnion V := by
    intro n hn
    obtain ⟨hnI, hE'⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hnI).1; omega
    have hfact := smoothPart_factored Z n
    have hs0 : 1 ≤ ArcsAL.sPart Z n := Nat.pos_of_ne_zero hfact.1
    have hsdvd := smoothPart_dvd Z n hn0
    refine mem_biUnion.mpr ⟨ArcsAL.sPart Z n, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hs0,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hsdvd).trans (mem_Icc.mp hnI).2⟩, hfact, hE'⟩
    · exact mem_filter.mpr ⟨hnI, hsdvd⟩
  have hV (d : ℕ) : (V d).card = M / d := by
    have hset : Icc 1 M = Ioc 0 M := by ext n; simp; omega
    dsimp [V]
    rw [hset, Nat.Ioc_filter_dvd_card_eq_div]
  have hcard : ((smoothBad M Z E).card : ℝ) ≤ ∑ d ∈ D, ((M / d : ℕ) : ℝ) := by
    have h := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
    simp only [hV, Nat.cast_sum] at *
    exact_mod_cast h
  have hweights : (∑ d ∈ D, ((M / d : ℕ) : ℝ)) ≤
      (M : ℝ) * E ^ (-δ) * ∑ d ∈ D, (d : ℝ) ^ (-1 + δ) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro d hd
    have hEd := (mem_filter.mp hd).2.2
    calc
      _ ≤ (M : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ ≤ (M : ℝ) * (E ^ (-δ) * (d : ℝ) ^ (-1 + δ)) := by
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_left (rankin_weight E d δ hE hEd hδ) (Nat.cast_nonneg M)
      _ = (M : ℝ) * E ^ (-δ) * (d : ℝ) ^ (-1 + δ) := by ring
  have heuler : (∑ d ∈ D, (d : ℝ) ^ (-1 + δ)) ≤ shiftedProduct Z := by
    exact finite_smooth_sum_le Z (-1 + δ) hb D (fun d hd => (mem_filter.mp hd).2.1)
  exact hcard.trans (hweights.trans (mul_le_mul_of_nonneg_left heuler (by positivity)))


theorem rough_prime_gt (Z : ℝ) (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime)
    (hpr : p ∣ ArcsAL.rPart Z n) : Z < (p : ℝ) := by
  by_contra hnot
  have hpZ : (p : ℝ) ≤ Z := le_of_not_gt hnot
  have hs := smoothPart_dvd Z n hn
  have hpn : p ∣ n := hpr.trans (Nat.div_dvd_of_dvd hs)
  have hpF : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hpS : p ^ n.factorization p ∣ ArcsAL.sPart Z n :=
    Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨hpF, hpZ⟩)
  have hbig := mul_dvd_mul hpS hpr
  dsimp [ArcsAL.rPart] at hbig
  rw [← pow_succ, Nat.mul_div_cancel' hs] at hbig
  exact Nat.pow_succ_factorization_not_dvd hn hp hbig

theorem square_reciprocal_tail (Z : ℝ) (S : Finset ℕ) (hZ : 2 ≤ Z)
    (hS : ∀ p ∈ S, Z < (p : ℝ)) :
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 2 / Z := by
  let K := ⌊Z⌋₊
  let B := max K (S.sup id)
  have hK2 : 2 ≤ K := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ Z)).mpr hZ
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hp2 (p : ℕ) (hp : p ∈ S) : 2 ≤ p := by
    have h := hS p hp
    have : (2 : ℝ) < p := hZ.trans_lt h
    exact_mod_cast this.le
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (S : Set ℕ) := by
    intro p hp q hq heq
    change p - 1 = q - 1 at heq
    have := hp2 p hp
    have := hp2 q hq
    omega
  have hsub : S.image (fun p => p - 1) ⊆ Icc K B := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    have hpk : K < p := (Nat.floor_lt (by linarith : (0 : ℝ) ≤ Z)).mpr (hS p hp)
    have hpb : p ≤ B := (Finset.le_sup (f := id) hp).trans (le_max_right _ _)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm (p : ℕ) (hp : p ∈ S) :
      1 / (p : ℝ) ^ 2 ≤ ((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹ := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2 p hp
    have hp0 : 0 < (p : ℝ) := by linarith
    rw [Nat.cast_sub (by have := hp2 p hp; omega)]
    push_cast
    rw [show (p : ℝ) - 1 + 1 = (p : ℝ) by ring]
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have heq : ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [hp0.ne', hp1.ne']
      <;> ring
    rw [heq]
    exact one_div_le_one_div_of_le (mul_pos hp0 hp1) (by nlinarith)
  have htel : (∑ j ∈ Icc K B, ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹)) =
      (K : ℝ)⁻¹ - ((B : ℝ) + 1)⁻¹ := by
    have h := Finset.sum_Icc_sub (show K ≤ B from le_max_left _ _) (fun j => (j : ℝ)⁻¹)
    push_cast at h
    have heq : (∑ j ∈ Icc K B, ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹)) =
        -(∑ j ∈ Icc K B, (((j : ℝ) + 1)⁻¹ - (j : ℝ)⁻¹)) := by
      rw [← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [heq, h]
    ring
  have hfloor : Z ≤ 2 * (K : ℝ) := by
    have hz := Nat.lt_floor_add_one Z
    have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    dsimp [K] at *
    linarith
  calc
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤
        ∑ p ∈ S, (((p - 1 : ℕ) : ℝ)⁻¹ - (((p - 1 : ℕ) : ℝ) + 1)⁻¹) := sum_le_sum hterm
    _ = ∑ j ∈ S.image (fun p : ℕ => p - 1), (((j : ℕ) : ℝ)⁻¹ - (((j : ℕ) : ℝ) + 1)⁻¹) :=
      (Finset.sum_image (f := fun j : ℕ => (j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹) hinj).symm
    _ ≤ ∑ j ∈ Icc K B, ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro j hj _
      have hj0 : (0 : ℝ) < j := by
        have := (mem_Icc.mp hj).1
        exact_mod_cast (by omega : 0 < j)
      exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) hj0).mpr (by linarith))
    _ ≤ (K : ℝ)⁻¹ := by
      rw [htel]
      have : 0 ≤ ((B : ℝ) + 1)⁻¹ := by positivity
      linarith
    _ ≤ 2 / Z := (le_div_iff₀ (by linarith : (0 : ℝ) < Z)).mpr (by
      have := (div_le_iff₀ hKpos).mpr hfloor
      simpa only [div_eq_mul_inv, mul_comm] using this)

theorem rough_nonsquarefree_count : RoughNonSquarefreeCount := by
  classical
  intro M Z hZ
  let P := (Icc 1 M).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ))
  let V : ℕ → Finset ℕ := fun p => (Icc 1 M).filter (fun n => p * p ∣ n)
  have hcover : roughBad M Z ⊆ P.biUnion V := by
    intro n hn
    obtain ⟨hnI, hbad⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hnI).1; omega
    have hex : ∃ p : ℕ, p.Prime ∧ p * p ∣ ArcsAL.rPart Z n := by
      simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not, exists_prop] using hbad
    obtain ⟨p, hp, hp2r⟩ := hex
    have hpr : p ∣ ArcsAL.rPart Z n := (dvd_mul_right p p).trans hp2r
    have hpd : p * p ∣ n := hp2r.trans (Nat.div_dvd_of_dvd (smoothPart_dvd Z n hn0))
    have hpn : p ∣ n := (dvd_mul_right p p).trans hpd
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨?_, hp, rough_prime_gt Z n p hn0 hp hpr⟩,
      mem_filter.mpr ⟨hnI, hpd⟩⟩
    exact mem_Icc.mpr ⟨hp.pos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn).trans (mem_Icc.mp hnI).2⟩
  have hV (p : ℕ) : (V p).card = M / (p * p) := by
    have hset : Icc 1 M = Ioc 0 M := by ext n; simp; omega
    dsimp [V]
    rw [hset, Nat.Ioc_filter_dvd_card_eq_div]
  have hcard : ((roughBad M Z).card : ℝ) ≤ ∑ p ∈ P, ((M / (p * p) : ℕ) : ℝ) := by
    have h := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
    simp only [hV] at h
    exact_mod_cast h
  calc
    ((roughBad M Z).card : ℝ) ≤ ∑ p ∈ P, ((M / (p * p) : ℕ) : ℝ) := hcard
    _ ≤ (M : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro p _
      have h := (Nat.cast_div_le (m := M) (n := p * p) : ((M / (p * p) : ℕ) : ℝ) ≤ _)
      simpa [Nat.cast_mul, pow_two, div_eq_mul_inv] using h
    _ ≤ (M : ℝ) * (2 / Z) := mul_le_mul_of_nonneg_left
      (square_reciprocal_tail Z P hZ (fun p hp => (mem_filter.mp hp).2.2)) (Nat.cast_nonneg M)
    _ = 2 * (M : ℝ) / Z := by ring

theorem rough_nonsquarefree_count_pos (M : ℕ) (Z : ℝ) (hZ : 0 < Z) :
    ((roughBad M Z).card : ℝ) ≤ 2 * (M : ℝ) / Z := by
  by_cases hZ2 : 2 ≤ Z
  · exact rough_nonsquarefree_count M Z hZ2
  have hcard : (roughBad M Z).card ≤ M := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  apply (by exact_mod_cast hcard : ((roughBad M Z).card : ℝ) ≤ M).trans
  apply (le_div_iff₀ hZ).mpr
  have := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hZ2)) (Nat.cast_nonneg M)
  nlinarith


theorem cauchy_exceptional : CauchyExceptional := by
  intro T S F a hST ha hF
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : ℕ => (1 : ℝ)) (fun n => ‖F n‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : (∑ n ∈ S, ‖F n‖ ^ 2) ≤ ∑ n ∈ T, a n ^ 2 := by
    calc
      _ ≤ ∑ n ∈ S, a n ^ 2 := by
        apply sum_le_sum
        intro n hn
        have h := hF n hn
        have h0 := norm_nonneg (F n)
        nlinarith
      _ ≤ ∑ n ∈ T, a n ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hST (fun n _ _ => sq_nonneg (a n))
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

/-- The same estimate bounds the norm of a sum with any coefficients in the unit disc. -/
theorem cauchy_unit_weight (T S : Finset ℕ) (F b : ℕ → ℂ) (a : ℕ → ℝ)
    (hST : S ⊆ T) (ha : ∀ n ∈ T, 0 ≤ a n) (hF : ∀ n ∈ S, ‖F n‖ ≤ a n)
    (hb : ∀ n ∈ S, ‖b n‖ ≤ 1) :
    ‖∑ n ∈ S, b n * F n‖ ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ T, a n ^ 2 := by
  have hnorm : ‖∑ n ∈ S, b n * F n‖ ≤ ∑ n ∈ S, ‖F n‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hb n hn) (norm_nonneg _)).trans_eq (one_mul _)
  have hcs := cauchy_exceptional T S F a hST ha hF
  nlinarith [norm_nonneg (∑ n ∈ S, b n * F n), sum_nonneg (fun n (_ : n ∈ S) => norm_nonneg (F n))]

end ReduceCore958

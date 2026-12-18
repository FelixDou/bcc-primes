import FundLemmaDefs

/-!
Statement-independent helpers for the fundamental lemma stage.
No plan module, plan proposition, or plan proof is imported.
-/

namespace FundLemmaComb

open Finset FundLemma
open Classical

lemma mem_primesLT {p : ℕ} {z : ℝ} :
    p ∈ primesLT z ↔ Nat.Prime p ∧ (p : ℝ) < z := by
  simp only [primesLT, mem_filter, mem_range, Nat.lt_ceil]
  exact and_comm

lemma primesLT_mono {w z : ℝ} (h : w ≤ z) : primesLT w ⊆ primesLT z := by
  intro p hp
  obtain ⟨hp, hpw⟩ := mem_primesLT.mp hp
  exact mem_primesLT.mpr ⟨hp, hpw.trans_le h⟩

lemma primesLT_eq_empty {z : ℝ} (hz : z ≤ 2) : primesLT z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hpz⟩ := mem_primesLT.mp hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith

lemma primesLT_filter_lt {p : ℕ} {z : ℝ} (hp : (p : ℝ) ≤ z) :
    (primesLT z).filter (fun q => q < p) = primesLT p := by
  ext q
  simp only [mem_filter, mem_primesLT]
  constructor
  · rintro ⟨⟨hq, _⟩, hqp⟩
    exact ⟨hq, by exact_mod_cast hqp⟩
  · rintro ⟨hq, hqp⟩
    exact ⟨⟨hq, hqp.trans_le hp⟩, by exact_mod_cast hqp⟩

/-- Ordered telescoping, with no sign restriction on the weights. -/
lemma prod_one_sub_eq {α : Type*} [LinearOrder α] (P : Finset α) (f : α → ℝ) :
    (∏ p ∈ P, (1 - f p)) =
      1 - ∑ p ∈ P, f p * ∏ q ∈ P.filter (fun q => q < p), (1 - f q) := by
  have h := Finset.prod_one_add_ordered P (fun p => -f p)
  simp only [← sub_eq_add_neg, neg_mul, sum_neg_distrib] at h
  exact h

lemma V_buchstab (g : ℕ → ℝ) (z : ℝ) :
    V g z = 1 - ∑ p ∈ primesLT z, g p * V g p := by
  rw [V, prod_one_sub_eq]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [primesLT_filter_lt (mem_primesLT.mp hp).2.le]
  rfl

/-- The product of zero-one factors is the indicator of avoiding the predicate. -/
lemma prod_avoid {α : Type*} (P : Finset α) (D : α → Prop) [DecidablePred D] :
    (∏ p ∈ P, (1 - (if D p then 1 else 0 : ℝ))) =
      if ∀ p ∈ P, ¬D p then 1 else 0 := by
  by_cases h : ∀ p ∈ P, ¬D p
  · rw [ite_eq_left h]
    apply prod_eq_one
    intro p hp
    rw [ite_eq_right (h p hp)]
    norm_num
  · push Not at h
    obtain ⟨p, hp, hD⟩ := h
    have hn : ¬∀ p ∈ P, ¬D p := fun h => h p hp hD
    rw [ite_eq_right hn]
    exact prod_eq_zero hp (by simp [hD])

/-- Buchstab identity for every natural m, including zero, and every real z. -/
lemma indicator_buchstab (m : ℕ) (z : ℝ) :
    (if ∀ p ∈ primesLT z, ¬p ∣ m then 1 else 0 : ℝ) =
      1 - ∑ p ∈ primesLT z,
        (if p ∣ m then 1 else 0 : ℝ) *
          (if ∀ q ∈ primesLT (p : ℝ), ¬q ∣ m then 1 else 0 : ℝ) := by
  have hV (w : ℝ) : V (fun p => if p ∣ m then 1 else 0) w =
      (if ∀ p ∈ primesLT w, ¬p ∣ m then 1 else 0 : ℝ) := by
    exact prod_avoid (primesLT w) (fun p => p ∣ m)
  simpa only [hV] using V_buchstab (fun p => if p ∣ m then 1 else 0) z

/-- Squarefreeness of d is unnecessary for the prime-step Mobius identity. -/
lemma moebius_mul_prime {p d : ℕ} (hp : Nat.Prime p) (hpd : ¬p ∣ d) :
    ArithmeticFunction.moebius (p * d) = -ArithmeticFunction.moebius d := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hpd), ArithmeticFunction.moebius_apply_prime hp]
  ring

lemma moebius_mul_prime_real {p d : ℕ} (hp : Nat.Prime p) (hpd : ¬p ∣ d) :
    (ArithmeticFunction.moebius (p * d) : ℝ) = -(ArithmeticFunction.moebius d : ℝ) := by
  rw [moebius_mul_prime hp hpd, Int.cast_neg]

/-- The frozen prime-support product is multiplicative on coprime arguments. -/
lemma gm_mul_of_coprime (g : ℕ → ℝ) {a b : ℕ} (hab : Nat.Coprime a b) :
    gm g (a * b) = gm g a * gm g b := by
  simp only [gm, hab.primeFactors_mul, prod_union hab.disjoint_primeFactors]

lemma gm_prime (g : ℕ → ℝ) {p : ℕ} (hp : Nat.Prime p) : gm g p = g p := by
  simp [gm, hp.primeFactors]

lemma gm_mul_prime (g : ℕ → ℝ) {p d : ℕ} (hp : Nat.Prime p) (hpd : ¬p ∣ d) :
    gm g (p * d) = g p * gm g d := by
  rw [gm_mul_of_coprime g (hp.coprime_iff_not_dvd.mpr hpd), gm_prime g hp]

lemma prime_not_dvd_prod {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {p : ℕ} (hp : Nat.Prime p) (hpP : p ∉ P) : ¬p ∣ ∏ q ∈ P, q := by
  intro h
  have hn : (∏ q ∈ P, q) ≠ 0 := prod_ne_zero_iff.mpr (fun q hq => (hP q hq).ne_zero)
  have hm := Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩
  rw [Nat.primeFactors_prod hP] at hm
  exact hpP hm

lemma squarefree_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hprime : Nat.Prime p := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    rw [prod_insert hp, Nat.squarefree_mul
      (hprime.coprime_iff_not_dvd.mpr (prime_not_dvd_prod hP' hprime hp))]
    exact ⟨hprime.squarefree, ih hP'⟩

lemma gm_prod_primes (g : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    gm g (∏ p ∈ P, p) = ∏ p ∈ P, g p := by
  rw [gm, Nat.primeFactors_prod hP]

lemma moebius_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    ArithmeticFunction.moebius (∏ p ∈ P, p) = (-1 : ℤ) ^ P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hprime : Nat.Prime p := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    rw [prod_insert hp, moebius_mul_prime hprime (prime_not_dvd_prod hP' hprime hp),
      ih hP', card_insert_of_notMem hp, pow_succ]
    ring

/-- The prime-product encoding is injective on finite sets of primes. -/
lemma prime_prod_injective {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ p ∈ Q, Nat.Prime p)
    (h : (∏ p ∈ P, p) = ∏ q ∈ Q, q) : P = Q := by
  simpa only [Nat.primeFactors_prod hP, Nat.primeFactors_prod hQ] using
    congrArg Nat.primeFactors h

lemma V_eq_one_of_le_two (g : ℕ → ℝ) {z : ℝ} (hz : z ≤ 2) : V g z = 1 := by
  simp [V, primesLT_eq_empty hz]

lemma V_nonneg (g : ℕ → ℝ) (z : ℝ) (hg : ∀ p ∈ primesLT z, g p ≤ 1) :
    0 ≤ V g z := by
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp))

lemma V_pos (g : ℕ → ℝ) (z : ℝ) (hg : ∀ p ∈ primesLT z, g p < 1) :
    0 < V g z := by
  exact prod_pos (fun p hp => sub_pos.mpr (hg p hp))

lemma V_le_one (g : ℕ → ℝ) (z : ℝ)
    (hg : ∀ p ∈ primesLT z, 0 ≤ g p ∧ g p ≤ 1) : V g z ≤ 1 := by
  exact prod_le_one₀ (fun p hp => sub_nonneg.mpr (hg p hp).2)
    (fun p hp => by linarith [(hg p hp).1])

/-- Only prime values below the larger endpoint are constrained. -/
lemma V_antitone (g : ℕ → ℝ) {w z : ℝ} (hwz : w ≤ z)
    (hg : ∀ p ∈ primesLT z, 0 ≤ g p ∧ g p ≤ 1) : V g z ≤ V g w := by
  exact prod_le_prod_of_subset_of_le_one₀ (primesLT_mono hwz)
    (fun p hp => sub_nonneg.mpr (hg p hp).2)
    (fun p hp _ => by linarith [(hg p hp).1])

/-- Splitting the Euler product at any real cutoff needs no sign assumption. -/
lemma V_split (g : ℕ → ℝ) {w z : ℝ} (hwz : w ≤ z) :
    V g z = V g w * ∏ p ∈ (primesLT z).filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p) := by
  have hlt : (primesLT z).filter (fun p : ℕ => (p : ℝ) < w) = primesLT w := by
    ext p
    simp only [mem_filter, mem_primesLT]
    constructor
    · rintro ⟨⟨hp, _⟩, hpw⟩
      exact ⟨hp, hpw⟩
    · rintro ⟨hp, hpw⟩
      exact ⟨⟨hp, hpw.trans_le hwz⟩, hpw⟩
  have h := prod_filter_mul_prod_filter_not (primesLT z)
    (fun p : ℕ => (p : ℝ) < w) (fun p => 1 - g p)
  simpa only [hlt, not_lt, V] using h.symm

section ElementarySymmetric

variable {α : Type*} [DecidableEq α]

/-- The elementary symmetric sum of weights on a finite set. -/
noncomputable def esymm (P : Finset α) (f : α → ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p

omit [DecidableEq α] in
lemma esymm_zero (P : Finset α) (f : α → ℝ) : esymm P f 0 = 1 := by
  simp [esymm]

omit [DecidableEq α] in
lemma esymm_eq_zero_of_card_lt (P : Finset α) (f : α → ℝ) {n : ℕ} (hn : P.card < n) :
    esymm P f n = 0 := by
  simp [esymm, powersetCard_eq_empty.mpr hn]

omit [DecidableEq α] in
lemma esymm_nonneg (P : Finset α) (f : α → ℝ) (n : ℕ)
    (hf : ∀ p ∈ P, 0 ≤ f p) : 0 ≤ esymm P f n := by
  apply sum_nonneg
  intro T hT
  exact prod_nonneg (fun p hp => hf p ((mem_powersetCard.mp hT).1 hp))

omit [DecidableEq α] in
lemma esymm_mono {P Q : Finset α} (hPQ : P ⊆ Q) (f : α → ℝ) (n : ℕ)
    (hf : ∀ p ∈ Q, 0 ≤ f p) : esymm P f n ≤ esymm Q f n := by
  apply sum_le_sum_of_subset_of_nonneg (powersetCard_mono hPQ)
  intro T hT _
  exact prod_nonneg (fun p hp => hf p ((mem_powersetCard.mp hT).1 hp))

/-- Erasing a specified member reindexes all subsets that contain it. -/
lemma sum_powersetCard_containing (P : Finset α) (f : α → ℝ) (n : ℕ)
    {p : α} (hp : p ∈ P) :
    (∑ T ∈ (P.powersetCard (n + 1)).filter (fun T => p ∈ T), ∏ q ∈ T, f q) =
      f p * esymm (P.erase p) f n := by
  rw [esymm, mul_sum]
  refine sum_bij' (fun T _ => T.erase p) (fun U _ => insert p U) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT, hpT⟩ := mem_filter.mp hT
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
    apply mem_powersetCard.mpr
    constructor
    · intro q hq
      obtain ⟨hqp, hqT⟩ := mem_erase.mp hq
      exact mem_erase.mpr ⟨hqp, hsub hqT⟩
    · rw [card_erase_of_mem hpT, hcard]
      omega
  · intro U hU
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
    have hpU : p ∉ U := fun h => (mem_erase.mp (hsub h)).1 rfl
    apply mem_filter.mpr
    constructor
    · apply mem_powersetCard.mpr
      exact ⟨insert_subset hp (hsub.trans (erase_subset p P)), by simp [hpU, hcard]⟩
    · exact mem_insert_self _ _
  · intro T hT
    exact insert_erase (mem_filter.mp hT).2
  · intro U hU
    have hpU : p ∉ U := fun h =>
      (mem_erase.mp ((mem_powersetCard.mp hU).1 h)).1 rfl
    exact erase_insert hpU
  · intro T hT
    exact (mul_prod_erase T f (mem_filter.mp hT).2).symm

/-- Exact incidence identity: mark one of the n+1 members of each subset. -/
lemma esymm_succ_mul (P : Finset α) (f : α → ℝ) (n : ℕ) :
    (n + 1 : ℝ) * esymm P f (n + 1) =
      ∑ p ∈ P, f p * esymm (P.erase p) f n := by
  calc
    (n + 1 : ℝ) * esymm P f (n + 1) =
        ∑ T ∈ P.powersetCard (n + 1), ∑ p ∈ T, ∏ q ∈ T, f q := by
      rw [esymm, mul_sum]
      apply sum_congr rfl
      intro T hT
      simp [(mem_powersetCard.mp hT).2]
    _ = ∑ T ∈ P.powersetCard (n + 1),
        ∑ p ∈ P, if p ∈ T then ∏ q ∈ T, f q else 0 := by
      apply sum_congr rfl
      intro T hT
      apply sum_subset_zero_on_sdiff (mem_powersetCard.mp hT).1
      · intro p hp
        exact ite_eq_right (mem_sdiff.mp hp).2
      · intro p hp
        exact (ite_eq_left hp).symm
    _ = ∑ p ∈ P, ∑ T ∈ P.powersetCard (n + 1),
        if p ∈ T then ∏ q ∈ T, f q else 0 := sum_comm
    _ = ∑ p ∈ P, f p * esymm (P.erase p) f n := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, sum_powersetCard_containing P f n hp]

lemma esymm_succ_le (P : Finset α) (f : α → ℝ) (n : ℕ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    (n + 1 : ℝ) * esymm P f (n + 1) ≤ (∑ p ∈ P, f p) * esymm P f n := by
  rw [esymm_succ_mul, sum_mul]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_left (esymm_mono (erase_subset p P) f n hf) (hf p hp)

lemma factorial_mul_esymm_le (P : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) :
    (n.factorial : ℝ) * esymm P f n ≤ (∑ p ∈ P, f p) ^ n := by
  induction n with
  | zero => simp [esymm]
  | succ n ih =>
    have hfac : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
    have hsum : 0 ≤ ∑ p ∈ P, f p := sum_nonneg hf
    calc
      ((n + 1).factorial : ℝ) * esymm P f (n + 1) =
          (n.factorial : ℝ) * ((n + 1 : ℝ) * esymm P f (n + 1)) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      _ ≤ (n.factorial : ℝ) * ((∑ p ∈ P, f p) * esymm P f n) :=
        mul_le_mul_of_nonneg_left (esymm_succ_le P f n hf) hfac
      _ = (∑ p ∈ P, f p) * ((n.factorial : ℝ) * esymm P f n) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ n :=
        mul_le_mul_of_nonneg_left ih hsum
      _ = (∑ p ∈ P, f p) ^ (n + 1) := by rw [pow_succ]; ring

/-- All finite sets, all depths, including n=0, empty sets and n>card P. -/
lemma elementary_symmetric_bound (P : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) :
    (∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) ≤
      (∑ p ∈ P, f p) ^ n / (n.factorial : ℝ) := by
  apply (le_div_iff₀ (show (0 : ℝ) < n.factorial by exact_mod_cast n.factorial_pos)).mpr
  simpa only [esymm, mul_comm] using factorial_mul_esymm_le P f hf n

/-- Drop any restrictions that select a subfamily of the n-element subsets. -/
lemma subfamily_symmetric_bound (P : Finset α) (F : Finset (Finset α))
    (f : α → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) (hF : F ⊆ P.powersetCard n) :
    (∑ T ∈ F, ∏ p ∈ T, f p) ≤ (∑ p ∈ P, f p) ^ n / (n.factorial : ℝ) := by
  apply le_trans _ (elementary_symmetric_bound P f hf n)
  apply sum_le_sum_of_subset_of_nonneg hF
  intro T hT _
  exact prod_nonneg (fun p hp => hf p ((mem_powersetCard.mp hT).1 hp))

/-- A common nonnegative bound for the extra factor may be pulled outside. -/
lemma weighted_subfamily_bound (P : Finset α) (F : Finset (Finset α))
    (f : α → ℝ) (w : Finset α → ℝ) (C : ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (hC : 0 ≤ C) (n : ℕ) (hF : F ⊆ P.powersetCard n)
    (hw : ∀ T ∈ F, w T ≤ C * ∏ p ∈ T, f p) :
    (∑ T ∈ F, w T) ≤ C * (∑ p ∈ P, f p) ^ n / (n.factorial : ℝ) := by
  calc
    (∑ T ∈ F, w T) ≤ ∑ T ∈ F, C * ∏ p ∈ T, f p := sum_le_sum hw
    _ = C * ∑ T ∈ F, ∏ p ∈ T, f p := (mul_sum F _ C).symm
    _ ≤ C * ((∑ p ∈ P, f p) ^ n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (subfamily_symmetric_bound P F f hf n hF) hC
    _ = C * (∑ p ∈ P, f p) ^ n / (n.factorial : ℝ) := by ring

end ElementarySymmetric

end FundLemmaComb

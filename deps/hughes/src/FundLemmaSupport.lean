import FundLemmaPlan
import FundLemmaComb

/-!
Real-beta support and sieve proofs. Combinatorial recursion proofs are adapted
from Jason Davies, LeanPool.IwaniecLinearSieve.Rosser and Depth (2026), Apache-2.0.
The definitions are imported unchanged from the frozen FundLemmaPlan.
-/
namespace FundLemmaSupport
open Finset FundLemma FundLemmaPlan FundLemmaComb
open Classical

lemma prime_of_mem_primesLT {p : ℕ} {z : ℝ} (hp : p ∈ primesLT z) : p.Prime :=
  (mem_primesLT.mp hp).1
lemma lt_of_mem_primesLT {p : ℕ} {z : ℝ} (hp : p ∈ primesLT z) : (p : ℝ) < z :=
  (mem_primesLT.mp hp).2
lemma primesLT_natCast_subset {p : ℕ} {z : ℝ} (hp : p ∈ primesLT z) :
    primesLT p ⊆ primesLT z := primesLT_mono (lt_of_mem_primesLT hp).le
lemma notMem_primesLT_self {p : ℕ} : p ∉ primesLT p := by simp [mem_primesLT]

theorem primesLT_induction {P : ℝ → Prop} (h : ∀ z, (∀ p ∈ primesLT z, P p) → P z) (z : ℝ) :
    P z := by
  suffices ∀ n : ℕ, ∀ z : ℝ, ⌈z⌉₊ = n → P z from this _ z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro z rfl
    exact h z fun p hp ↦ ih p (by simpa using Finset.mem_range.mp (Finset.mem_filter.mp hp).1) p (by simp)

variable {beta : ℝ} {lower : Bool} {y z : ℝ} {p d : ℕ}

theorem mem_admitted :
    p ∈ admitted beta lower y z ↔ p ∈ primesLT z ∧ (lower = true ∨ (p : ℝ) ^ (beta + 1) < y) :=
  mem_filter

@[simp] theorem admitted_true : admitted beta true y z = primesLT z := by
  simp [admitted]

theorem admitted_false :
    admitted beta false y z = (primesLT z).filter fun p : ℕ ↦ (p : ℝ) ^ (beta + 1) < y := by
  simp [admitted]

theorem admitted_subset : admitted beta lower y z ⊆ primesLT z :=
  filter_subset _ _

theorem B_eq (lower : Bool) (y z : ℝ) :
    B beta lower y z = insert 1 ((admitted beta lower y z).biUnion fun p ↦
      (B beta (!lower) (y / p) p).image (p * ·)) := by
  rw [B]
  ext d
  simp

theorem one_mem_B : 1 ∈ B beta lower y z := by
  rw [B_eq]
  exact mem_insert_self _ _

theorem mem_B : d ∈ B beta lower y z ↔
    d = 1 ∨ ∃ p ∈ admitted beta lower y z, ∃ e ∈ B beta (!lower) (y / p) p, d = p * e := by
  rw [B_eq]
  simp [eq_comm (a := d)]

/-- Elements of `B beta lower y z` are squarefree products of primes below `z`. -/
theorem squarefree_and_primeFactors_subset (hd : d ∈ B beta lower y z) :
    Squarefree d ∧ d.primeFactors ⊆ primesLT z := by
  induction z using primesLT_induction generalizing lower y d with
  | h z ih =>
    rcases mem_B.1 hd with rfl | ⟨p, hp, e, he, rfl⟩
    · simp
    have hpz := admitted_subset hp
    have hpp := prime_of_mem_primesLT hpz
    obtain ⟨hse, hpe⟩ := ih p hpz he
    have hne : ¬ p ∣ e := fun h ↦
      notMem_primesLT_self (hpe (Nat.mem_primeFactors.2 ⟨hpp, h, hse.ne_zero⟩))
    refine ⟨Nat.squarefree_mul_iff.2 ⟨(Nat.Prime.coprime_iff_not_dvd hpp).2 hne,
      hpp.squarefree, hse⟩, ?_⟩
    rw [Nat.primeFactors_mul hpp.ne_zero hse.ne_zero, hpp.primeFactors]
    exact union_subset (singleton_subset_iff.2 hpz) (hpe.trans (primesLT_natCast_subset hpz))

theorem squarefree_of_mem_B (hd : d ∈ B beta lower y z) : Squarefree d :=
  (squarefree_and_primeFactors_subset hd).1

theorem primeFactors_subset_of_mem_B (hd : d ∈ B beta lower y z) :
    d.primeFactors ⊆ primesLT z :=
  (squarefree_and_primeFactors_subset hd).2

theorem pos_of_mem_B (hd : d ∈ B beta lower y z) : 0 < d :=
  Nat.pos_of_ne_zero (squarefree_of_mem_B hd).ne_zero

theorem lt_of_prime_dvd_of_mem_B {q : ℕ} (hq : q.Prime) (hd : d ∈ B beta lower y z)
    (hqd : q ∣ d) : (q : ℝ) < z :=
  lt_of_mem_primesLT <| primeFactors_subset_of_mem_B hd <|
    Nat.mem_primeFactors.2 ⟨hq, hqd, (pos_of_mem_B hd).ne'⟩

theorem not_dvd_of_mem_B (hp : p.Prime) (hd : d ∈ B beta lower y p) : ¬ p ∣ d :=
  fun h ↦ (lt_irrefl _) (lt_of_prime_dvd_of_mem_B hp hd h)

theorem coprime_of_mem_B (hp : p.Prime) (hd : d ∈ B beta lower y p) :
    p.Coprime d :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_of_mem_B hp hd)


theorem pairwiseDisjoint_B_image (lower : Bool) (y z : ℝ) :
    (admitted beta lower y z : Set ℕ).PairwiseDisjoint fun p ↦
      (B beta (!lower) (y / p) p).image (p * ·) := by
  intro p hp q hq hpq
  simp only [Function.onFun]
  rw [disjoint_left]
  simp only [mem_image, not_exists, not_and]
  rintro _ ⟨d, hd, rfl⟩ e he hde
  have hp' := prime_of_mem_primesLT (admitted_subset hp)
  have hq' := prime_of_mem_primesLT (admitted_subset hq)
  have key : ∀ {p q d e : ℕ}, p.Prime → q.Prime → p ≠ q → e ∈ B beta (!lower) (y / q) q →
      q * e = p * d → (p : ℝ) < q := by
    intro p q d e hp hq hpq he h
    have : p ∣ q * e := h ▸ dvd_mul_right p d
    rcases (Nat.Prime.dvd_mul hp).1 this with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 h') hpq
    · exact lt_of_prime_dvd_of_mem_B hp he h'
  exact lt_asymm (key hp' hq' hpq he hde) (key hq' hp' (Ne.symm hpq) hd hde.symm)

theorem one_notMem_biUnion_B (lower : Bool) (y z : ℝ) :
    1 ∉ (admitted beta lower y z).biUnion fun p ↦
      (B beta (!lower) (y / p) p).image (p * ·) := by
  simp only [mem_biUnion, mem_image, not_exists, not_and]
  intro p hp d _ h
  exact (prime_of_mem_primesLT (admitted_subset hp)).one_lt.ne'
    (Nat.eq_one_of_mul_eq_one_right h)

/-- Sums over `B beta` unfold along the recursion. -/
theorem sum_B {M : Type*} [AddCommMonoid M] (f : ℕ → M) (lower : Bool) (y z : ℝ) :
    ∑ d ∈ B beta lower y z, f d =
      f 1 + ∑ p ∈ admitted beta lower y z, ∑ d ∈ B beta (!lower) (y / p) p, f (p * d) := by
  rw [B_eq, sum_insert (one_notMem_biUnion_B lower y z),
    sum_biUnion (pairwiseDisjoint_B_image lower y z)]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left (prime_of_mem_primesLT (admitted_subset hp)).pos h

/-- The size of the sieve support satisfies the same recursion as the set. -/
theorem card_B (lower : Bool) (y z : ℝ) :
    #(B beta lower y z) = 1 + ∑ p ∈ admitted beta lower y z, #(B beta (!lower) (y / p) p) := by
  simpa using sum_B (fun _ ↦ (1 : ℕ)) lower y z

theorem card_primeFactors_mul_of_mem_B (hp : p.Prime)
    (hd : d ∈ B beta lower y p) : #(p * d).primeFactors = #d.primeFactors + 1 := by
  rw [Nat.primeFactors_mul hp.ne_zero (pos_of_mem_B hd).ne', hp.primeFactors,
    singleton_union, card_insert_of_notMem]
  exact fun h ↦ not_dvd_of_mem_B hp hd (Nat.dvd_of_mem_primeFactors h)


lemma B_of_le_two (beta y z : ℝ) (lower : Bool) (hz : z ≤ 2) :
    B beta lower y z = {1} := by
  rw [B_eq]
  simp [admitted, primesLT_eq_empty hz]

lemma primesLT_three : primesLT 3 = {2} := by
  norm_num [primesLT]
  decide

lemma primesLT_four : primesLT 4 = {2, 3} := by
  norm_num [primesLT]
  decide

lemma B_two_three (lower : Bool) (y : ℝ) :
    B 2 lower y 3 = if lower = true ∨ 8 < y then {1, 2} else {1} := by
  have ha : admitted 2 lower y 3 = if lower = true ∨ 8 < y then {2} else ∅ := by
    unfold admitted
    rw [primesLT_three, filter_singleton]
    norm_num [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [B_eq, ha]
  split_ifs <;> simp [B_of_le_two]

lemma pin_24 : B 2 true 24 4 = {1, 2, 3} := by
  rw [B_eq, admitted_true, primesLT_four]
  norm_num [B_of_le_two, B_two_three]

lemma pin_25 : B 2 true 25 4 = {1, 2, 3, 6} := by
  rw [B_eq, admitted_true, primesLT_four]
  norm_num [B_of_le_two, B_two_three]
  decide

lemma pin_8 : B 2 false 8 3 = {1} := by
  norm_num [B_two_three]

lemma pin_17_half : B 2 false (17 / 2) 3 = {1, 2} := by
  norm_num [B_two_three]

@[simp] lemma mu_one : mu 1 = 1 := by simp [mu]

lemma mu_mul_of_mem_B (hp : p.Prime) (hd : d ∈ B beta lower y p) :
    mu (p * d) = -mu d := by
  exact moebius_mul_prime_real hp (not_dvd_of_mem_B hp hd)

lemma indicator_nonneg (z : ℝ) (m : ℕ) : 0 ≤ indicator z m := by
  unfold indicator
  split_ifs <;> norm_num

lemma indicator_eq (z : ℝ) (m : ℕ) :
    indicator z m = 1 - ∑ p ∈ (primesLT z).filter (· ∣ m), indicator p m := by
  simpa only [indicator, sum_filter, ite_mul, one_mul, zero_mul] using
    indicator_buchstab m z

theorem sieve_eq (lower : Bool) (y z : ℝ) (m : ℕ) :
    sieve beta lower y z m =
      1 - ∑ p ∈ (admitted beta lower y z).filter (· ∣ m), sieve beta (!lower) (y / p) p m := by
  rw [sieve, sum_filter, sum_B, sum_filter, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [one_dvd, ite_true, mu_one]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  have hp' := prime_of_mem_primesLT (admitted_subset hp)
  split_ifs with hpm
  · rw [sieve, sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    have key : p * d ∣ m ↔ d ∣ m :=
      ⟨fun h ↦ (dvd_mul_left d p).trans h,
        fun h ↦ Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_of_mem_B hp' hd) hpm h⟩
    simp only [key, mu_mul_of_mem_B hp' hd]
    split_ifs <;> simp
  · simp only [neg_zero]
    refine sum_eq_zero fun d _ ↦ ?_
    rw [ite_eq_right]
    exact fun h ↦ hpm ((dvd_mul_right p d).trans h)


/-- The sieve beta property of Rosser's weights, for every `m`:
`∑_{d ∈ D⁻, d ∣ m} μ(d) ≤ [(m, P(z)) = 1] ≤ ∑_{d ∈ D⁺, d ∣ m} μ(d)`. -/
theorem sieve_le_indicator_le (beta y z : ℝ) (m : ℕ) :
    sieve beta true y z m ≤ indicator z m ∧ indicator z m ≤ sieve beta false y z m := by
  induction z using primesLT_induction generalizing y with
  | h z ih =>
    constructor
    · rw [sieve_eq, indicator_eq, admitted_true]
      refine sub_le_sub_left (sum_le_sum fun p hp ↦ ?_) _
      exact (ih p (mem_filter.1 hp).1 (y / p)).2
    · rw [sieve_eq, indicator_eq]
      refine sub_le_sub_left ?_ _
      calc ∑ p ∈ (admitted beta false y z).filter (· ∣ m), sieve beta (!false) (y / p) p m
          ≤ ∑ p ∈ (admitted beta false y z).filter (· ∣ m), indicator p m :=
            sum_le_sum fun p hp ↦
              (ih p (admitted_subset (mem_filter.1 hp).1) (y / p)).1
        _ ≤ ∑ p ∈ (primesLT z).filter (· ∣ m), indicator p m :=
            sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ admitted_subset)
              fun p _ _ ↦ indicator_nonneg p m


/-- A nontrivial upper element, or a lower element of depth at least two,
is below the level whenever beta is at least one. No cutoff hypothesis is used. -/
theorem lt_of_mem_B (hbeta : 1 ≤ beta) (hd : d ∈ B beta lower y z)
    (hω : (if lower then 2 else 1) ≤ #d.primeFactors) : (d : ℝ) < y := by
  induction z using primesLT_induction generalizing lower y d with
  | h z ih =>
    rcases mem_B.1 hd with rfl | ⟨p, hp, e, he, rfl⟩
    · cases lower <;> simp at hω
    have hpz := admitted_subset hp
    have hpp := prime_of_mem_primesLT hpz
    have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [card_primeFactors_mul_of_mem_B hpp he] at hω
    have key : (if (!lower) then 2 else 1) ≤ #e.primeFactors → ((p * e : ℕ) : ℝ) < y := by
      intro h
      have := ih p hpz he h
      push_cast
      rwa [lt_div_iff₀' hpos] at this
    cases lower
    · rw [mem_admitted] at hp
      have hcut : (p : ℝ) ^ (beta + 1) < y := hp.2.resolve_left (by simp)
      by_cases h2 : 2 ≤ #e.primeFactors
      · exact key (by simpa using h2)
      have he' : e ≤ p ^ #e.primeFactors := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (squarefree_of_mem_B he)]
        exact prod_le_pow_card _ _ _ fun q hq ↦
          (Nat.cast_lt.1 (lt_of_mem_primesLT (primeFactors_subset_of_mem_B he hq))).le
      have hpe : p * e ≤ p ^ 2 := by
        calc p * e ≤ p * p ^ #e.primeFactors := Nat.mul_le_mul_left p he'
          _ = p ^ (#e.primeFactors + 1) := by ring
          _ ≤ p ^ 2 := Nat.pow_le_pow_right hpp.pos (by omega)
      have hpow : (p : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ (beta + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hpp.one_lt.le) (by norm_num; linarith)
      exact (le_trans (by exact_mod_cast hpe) hpow).trans_lt hcut
    · exact key (by simp at hω ⊢; omega)

/-- The low-depth exception is either 1 or a single prime below z. -/
theorem lt_of_mem_B_level (hbeta : 1 ≤ beta) (hz : 2 ≤ z) (hzy : z ≤ y)
    (hd : d ∈ B beta lower y z) : (d : ℝ) < y := by
  by_cases h2 : 2 ≤ #d.primeFactors
  · exact lt_of_mem_B hbeta hd (by split_ifs <;> omega)
  by_cases hd1 : d = 1
  · subst d
    norm_num only [Nat.cast_one]
    linarith
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hqmem : q ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqd, (squarefree_of_mem_B hd).ne_zero⟩
  have hsingleton : d.primeFactors = {q} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hqmem, fun p hp => ?_⟩
    exact card_le_one.mp (by omega) p hp q hqmem
  have hdq : d = q := by
    rw [← Nat.prod_primeFactors_of_squarefree (squarefree_of_mem_B hd), hsingleton]
    simp
  rw [hdq]
  exact (lt_of_prime_dvd_of_mem_B hq hd hqd).trans_le hzy

theorem B_subset_lvl (beta y z : ℝ) (lower : Bool)
    (hbeta : 1 ≤ beta) (hz : 2 ≤ z) (hzy : z ≤ y) :
    B beta lower y z ⊆ lvl z y := by
  intro d hd
  refine mem_filter.mpr ⟨?_, squarefree_of_mem_B hd, ?_⟩
  · exact mem_range.mpr (Nat.lt_ceil.mpr (lt_of_mem_B_level hbeta hz hzy hd))
  · intro p hp
    exact lt_of_mem_primesLT (primeFactors_subset_of_mem_B hd hp)

theorem sieveSupport : SieveSupport := by
  refine ⟨sieve_le_indicator_le, ?_, B_subset_lvl, pin_24, pin_25, pin_8, pin_17_half⟩
  intro beta y z lower d hd
  exact ⟨squarefree_of_mem_B hd,
    fun p hp => lt_of_mem_primesLT (primeFactors_subset_of_mem_B hd hp)⟩


end FundLemmaSupport

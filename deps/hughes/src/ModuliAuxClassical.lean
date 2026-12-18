import Mathlib
import FundLemmaDefs
import ModuliDefs

set_option autoImplicit false
namespace ModuliAux

open Finset

noncomputable section

/-! L1. -/

def elementaryFactor (n : ℕ) : ℝ := 1 - 1 / (n : ℝ) ^ 2

/-- L1, inclusive natural interval 2,...,N. -/
theorem L1_product (N : ℕ) (hN : 2 ≤ N) :
    (∏ n ∈ Finset.Icc 2 N, (1 - 1 / (n : ℝ) ^ 2)) =
      ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  -- API? Nat.le_induction: induction starting at 2, with hn : 2 ≤ n.
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hset : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
      rw [hset, Finset.prod_insert hnot, ih]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      push_cast
      field_simp [ne_of_gt hnpos, ne_of_gt hn1pos]
      <;> ring

/-- The strict lower bound in L1. -/
theorem L1_gt_half (N : ℕ) (hN : 2 ≤ N) :
    (1 / 2 : ℝ) < ∏ n ∈ Finset.Icc 2 N, (1 - 1 / (n : ℝ) ^ 2) := by
  rw [L1_product N hN]
  have hnpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  apply (lt_div_iff₀ (show (0 : ℝ) < 2 * (N : ℝ) by positivity)).2
  nlinarith

lemma elementaryFactor_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ elementaryFactor n ∧ elementaryFactor n ≤ 1 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hfrac : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hnpos)).2
    nlinarith
  have hfrac0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
  constructor <;> dsimp [elementaryFactor] <;> linarith

/-! A finite-product helper, proved here rather than relying on an uncertain
`Finset.prod_le_prod_of_subset_of_le_one` interface. -/

lemma product_antitone_of_unit_interval
    (s t : Finset ℕ) (f : ℕ → ℝ) :
    s ⊆ t → (∀ n ∈ t, 0 ≤ f n) → (∀ n ∈ t, f n ≤ 1) →
      (∏ n ∈ t, f n) ≤ ∏ n ∈ s, f n := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
      intro hst h0 h1
      have hs : s = ∅ := Finset.subset_empty.mp hst
      subst s
      simp
  | @insert a t hat ih =>
      intro hst h0 h1
      have h0t : ∀ n ∈ t, 0 ≤ f n := by
        intro n hn
        exact h0 n (Finset.mem_insert_of_mem hn)
      have h1t : ∀ n ∈ t, f n ≤ 1 := by
        intro n hn
        exact h1 n (Finset.mem_insert_of_mem hn)
      by_cases has : a ∈ s
      · have herase : s.erase a ⊆ t := by
          intro n hn
          have hns : n ∈ s := (Finset.mem_erase.mp hn).2
          have hna : n ≠ a := (Finset.mem_erase.mp hn).1
          exact (Finset.mem_insert.mp (hst hns)).resolve_left hna
        have hrec := ih (s := s.erase a) herase h0t h1t
        calc
          (∏ n ∈ insert a t, f n) = f a * ∏ n ∈ t, f n :=
            Finset.prod_insert hat
          _ ≤ f a * ∏ n ∈ s.erase a, f n :=
            mul_le_mul_of_nonneg_left hrec (h0 a (by simp))
          _ = ∏ n ∈ s, f n := by
            conv_rhs => rw [← Finset.insert_erase has]
            rw [Finset.prod_insert (by simp)]
      · have hst' : s ⊆ t := by
          intro n hn
          rcases Finset.mem_insert.mp (hst hn) with hna | hnt
          · subst n
            exact (has hn).elim
          · exact hnt
        have ht0 : 0 ≤ ∏ n ∈ t, f n := Finset.prod_nonneg h0t
        calc
          (∏ n ∈ insert a t, f n) = f a * ∏ n ∈ t, f n :=
            Finset.prod_insert hat
          _ ≤ 1 * ∏ n ∈ t, f n :=
            mul_le_mul_of_nonneg_right (h1 a (by simp)) ht0
          _ = ∏ n ∈ t, f n := one_mul _
          _ ≤ ∏ n ∈ s, f n := ih (s := s) hst' h0t h1t

/-! L2. Natural cutoff plus the real V definition. -/

/-- A finite realization of the primes p ≤ W, for W ≥ 0. -/
def primesLE (W : ℝ) : Finset ℕ :=
  (Finset.range (⌊W⌋₊ + 1)).filter Nat.Prime

/-- Defined on every natural; only its values at primes are used. -/
def sieveG (h : ℕ) (ν : ℤ) (q : ℕ) : ℝ :=
  if q = 2 ∨ q ∣ h * ν.natAbs then 0 else 1 / ((q : ℝ) - 1)

def cW (W : ℝ) : ℝ := ∏ p ∈ primesLE W, (p : ℝ) / ((p : ℝ) - 1)

def cutoff (W : ℝ) : ℝ := ((⌊W⌋₊ + 1 : ℕ) : ℝ)

lemma nat_le_floor_iff_real (W : ℝ) (hW : 0 ≤ W) (p : ℕ) :
    p ≤ ⌊W⌋₊ ↔ (p : ℝ) ≤ W := by
  -- API? Nat.floor_le and Nat.lt_floor_add_one: exact argument syntax.
  have hlo : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hW
  have hhi : W < (⌊W⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one W
  constructor
  · intro hp
    have : (p : ℝ) ≤ (⌊W⌋₊ : ℝ) := by exact_mod_cast hp
    linarith
  · intro hp
    have : (p : ℝ) < ((⌊W⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have : p < ⌊W⌋₊ + 1 := by exact_mod_cast this
    omega

/-- Precise prime membership, including integral W. -/
theorem mem_primesLE (W : ℝ) (hW : 0 ≤ W) (p : ℕ) :
    p ∈ primesLE W ↔ Nat.Prime p ∧ (p : ℝ) ≤ W := by
  simp only [primesLE, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp,hprime⟩
    exact ⟨hprime, (nat_le_floor_iff_real W hW p).1 (by omega)⟩
  · rintro ⟨hprime,hp⟩
    have hpf := (nat_le_floor_iff_real W hW p).2 hp
    exact ⟨by omega, hprime⟩

/-- The cutoff identity required by L2. -/
theorem primesLT_cutoff_eq (W : ℝ) :
    FundLemma.primesLT (cutoff W) = primesLE W := by
  -- API? Nat.ceil_natCast should be a simp lemma at this natural cast.
  simp only [FundLemma.primesLT, cutoff, primesLE, Nat.ceil_natCast]

/-- A version explicitly identifying the primesLT set with p ≤ W. -/
theorem mem_primesLT_cutoff (W : ℝ) (hW : 0 ≤ W) (p : ℕ) :
    p ∈ FundLemma.primesLT (cutoff W) ↔ Nat.Prime p ∧ (p : ℝ) ≤ W := by
  rw [primesLT_cutoff_eq]
  exact mem_primesLE W hW p

lemma normalized_factor_lower (g : ℕ → ℝ) (q : ℕ) (hq : 3 ≤ q)
    (hg : g q ≤ 1 / ((q : ℝ) - 1)) :
    elementaryFactor (q - 1) ≤
      ((q : ℝ) / ((q : ℝ) - 1)) * (1 - g q) := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    norm_num [Nat.cast_sub (show 1 ≤ q by omega)]
  have hid : elementaryFactor (q - 1) =
      ((q : ℝ) / ((q : ℝ) - 1)) * (1 - 1 / ((q : ℝ) - 1)) := by
    dsimp [elementaryFactor]
    rw [hcast]
    field_simp
    <;> ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hg 1) (by positivity)

/-- Normalization for every density below the full odd-prime density. -/
theorem cW_mul_V_ge_one (W : ℝ) (hW : 2 ≤ W)
    (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q ∈ primesLE W, 3 ≤ q → g q ≤ 1 / ((q : ℝ) - 1)) :
    1 ≤ cW W * FundLemma.V g (cutoff W) := by
  classical
  let M : ℕ := ⌊W⌋₊
  let P : Finset ℕ := primesLE W
  let S : Finset ℕ := P.erase 2
  let T : Finset ℕ := S.image (fun q => q - 1)
  let A : ℕ → ℝ := fun q =>
    ((q : ℝ) / ((q : ℝ) - 1)) * (1 - g q)
  have hW0 : 0 ≤ W := by linarith
  have hM : 2 ≤ M := (nat_le_floor_iff_real W hW0 2).2 hW
  have h2 : 2 ∈ P := (mem_primesLE W hW0 2).2 ⟨by norm_num, hW⟩
  have hS : ∀ q ∈ S, 3 ≤ q ∧ q ≤ M := by
    intro q hq
    have hqP : q ∈ P := (Finset.mem_erase.mp hq).2
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
    have hprime : Nat.Prime q := ((mem_primesLE W hW0 q).1 hqP).1
    have hlow : 2 ≤ q := hprime.two_le
    have hhigh : q ≤ M := by
      have hmem : q < ⌊W⌋₊ + 1 ∧ Nat.Prime q := by
        simpa only [P, primesLE, Finset.mem_filter, Finset.mem_range] using hqP
      dsimp [M]
      omega
    exact ⟨by omega, hhigh⟩
  have hTsub : T ⊆ Finset.Icc 2 M := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
    have hq' := hS q hq
    simp only [Finset.mem_Icc]
    omega
  have hprod_all :
      (∏ n ∈ Finset.Icc 2 M, elementaryFactor n) ≤ ∏ n ∈ T, elementaryFactor n := by
    apply product_antitone_of_unit_interval T (Finset.Icc 2 M) elementaryFactor hTsub
    · intro n hn
      exact (elementaryFactor_bounds n (Finset.mem_Icc.mp hn).1).1
    · intro n hn
      exact (elementaryFactor_bounds n (Finset.mem_Icc.mp hn).1).2
  have himage : (∏ n ∈ T, elementaryFactor n) =
      ∏ q ∈ S, elementaryFactor (q - 1) := by
    -- API? Finset.prod_image: injectivity is required only on S.
    dsimp [T]
    apply Finset.prod_image
    intro q hq r hr heq
    change q - 1 = r - 1 at heq
    have hq' := (hS q hq).1
    have hr' := (hS r hr).1
    omega
  have hprod_factors :
      (∏ q ∈ S, elementaryFactor (q - 1)) ≤ ∏ q ∈ S, A q := by
    -- API? Finset.prod_le_prod: nonnegativity of smaller factors, then pointwise ≤.
    apply Finset.prod_le_prod₀
    · intro q hq
      exact (elementaryFactor_bounds (q - 1) (by have := hS q hq; omega)).1
    · intro q hq
      exact normalized_factor_lower g q (hS q hq).1
        (hg q (Finset.mem_erase.mp hq).2 (hS q hq).1)
  have hA2 : A 2 = 2 := by norm_num [A, hg2]
  have hsplit : (∏ q ∈ P, A q) = 2 * ∏ q ∈ S, A q := by
    calc
      (∏ q ∈ P, A q) = ∏ q ∈ insert 2 (P.erase 2), A q := by
        rw [Finset.insert_erase h2]
      _ = A 2 * ∏ q ∈ P.erase 2, A q := Finset.prod_insert (by simp)
      _ = 2 * ∏ q ∈ S, A q := by rw [hA2]
  have hcombined : cW W * FundLemma.V g (cutoff W) =
      2 * ∏ q ∈ S, A q := by
    unfold cW FundLemma.V
    rw [primesLT_cutoff_eq, ← Finset.prod_mul_distrib]
    exact hsplit
  have hhalf : (1 / 2 : ℝ) < ∏ n ∈ Finset.Icc 2 M, elementaryFactor n := by
    exact L1_gt_half M hM
  have hchain : (∏ n ∈ Finset.Icc 2 M, elementaryFactor n) ≤ ∏ q ∈ S, A q := by
    exact hprod_all.trans (himage.le.trans hprod_factors)
  rw [hcombined]
  nlinarith

/-- Divisibility may remove any primes, including when h or ν is zero. -/
theorem L2_cW_mul_V_ge_one (W : ℝ) (hW : 2 ≤ W) (h : ℕ) (ν : ℤ) :
    1 ≤ cW W * FundLemma.V (sieveG h ν) (cutoff W) := by
  apply cW_mul_V_ge_one W hW (sieveG h ν) (by simp [sieveG])
  intro q _hq hq3
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  unfold sieveG
  split_ifs
  · exact div_nonneg (by norm_num) (by linarith)
  · exact le_refl _

/-- Our normalization is exactly the frozen model at the rough integer 1. -/
theorem cW_eq_Lw_one (W : ℝ) : cW W = Moduli.Lw W 1 := by
  have hset : primesLE W = (Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime := by
    ext p
    simp only [primesLE, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hle, hp⟩
      exact ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨by omega, hp⟩
  simp only [cW, hset, Moduli.Lw, Nat.primeFactors_one,
    Finset.notMem_empty, false_implies, implies_true, ite_true, mul_one]

/-- Direct frozen-normalization statement, with no restrictions at nonprimes. -/
theorem Lw_one_mul_V_ge_one (W : ℝ) (hW : 2 ≤ W)
    (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q ∈ FundLemma.primesLT (cutoff W),
      3 ≤ q → g q ≤ 1 / ((q : ℝ) - 1)) :
    1 ≤ Moduli.Lw W 1 * FundLemma.V g (cutoff W) := by
  rw [← cW_eq_Lw_one]
  apply cW_mul_V_ge_one W hW g hg2
  simpa only [primesLT_cutoff_eq] using hg

/-! L3. Count distinct integers; the box image need not be injective. -/

noncomputable def properPrimePowers (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter
    (fun n => ∃ p j : ℕ, Nat.Prime p ∧ 2 ≤ j ∧ n = p ^ j)

def powerBox (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))

/-- Elementary base monotonicity for natural powers, proved locally. -/
lemma nat_power_mono_base (a b j : ℕ) (hab : a ≤ b) : a ^ j ≤ b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      simpa only [pow_succ] using Nat.mul_le_mul ih hab

/-- Elementary exponent monotonicity, proved locally. -/
lemma nat_power_mono_exponent (p a b : ℕ) (hp : 1 ≤ p) (hab : a ≤ b) :
    p ^ a ≤ p ^ b := by
  -- API? Nat.le_induction, as in L1.
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
      calc
        p ^ a ≤ p ^ b := ih
        _ ≤ p ^ (b + 1) := by
          simpa only [mul_one, pow_succ] using Nat.mul_le_mul_left (p ^ b) hp

/-- Bounding a prime power's base and exponent, with natural logarithm (base 2). -/
lemma prime_power_in_box (N p j : ℕ) (hp : Nat.Prime p)
    (hj : 2 ≤ j) (hpow : p ^ j ≤ N) :
    (p,j) ∈ powerBox N := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  have hsq : p * p ≤ N := by
    have hmono : p ^ 2 ≤ p ^ j := nat_power_mono_exponent p 2 j hp1 hj
    simpa only [pow_two] using hmono.trans hpow
  have hbase : p ≤ Nat.sqrt N := by
    -- API? Nat.le_sqrt: p ≤ sqrt N ↔ p*p ≤ N.
    exact Nat.le_sqrt.mpr hsq
  have htwo : 2 ^ j ≤ N := by
    exact (nat_power_mono_base 2 p j hp2).trans hpow
  have hexp : j ≤ Nat.log 2 N := by
    -- API? Nat.le_log_of_pow_le: expected base hypothesis 1 < 2.
    exact Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ)) htwo
  simp only [powerBox, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hp1,hbase⟩,⟨hj,hexp⟩⟩

/-- Stronger integer version of L3. Natural subtraction handles small N. -/
theorem L3_integer (N : ℕ) :
    (properPrimePowers N).card ≤ Nat.sqrt N * (Nat.log 2 N - 1) := by
  classical
  have hsub : properPrimePowers N ⊆
      (powerBox N).image (fun a : ℕ × ℕ => a.1 ^ a.2) := by
    intro n hn
    have hn' : n ∈ Finset.Icc 1 N ∧
        ∃ p j : ℕ, Nat.Prime p ∧ 2 ≤ j ∧ n = p ^ j := by
      simpa only [properPrimePowers, Finset.mem_filter] using hn
    rcases hn'.2 with ⟨p,j,hp,hj,heq⟩
    have hpow : p ^ j ≤ N := by
      rw [← heq]
      exact (Finset.mem_Icc.mp hn'.1).2
    exact Finset.mem_image.mpr ⟨(p,j), prime_power_in_box N p j hp hj hpow, heq.symm⟩
  have hcard1 : (Finset.Icc 1 (Nat.sqrt N)).card = Nat.sqrt N := by
    -- API? Nat.card_Icc (not Finset.card_Icc) is the expected Nat-interval API.
    rw [Nat.card_Icc]
    omega
  have hcard2 : (Finset.Icc 2 (Nat.log 2 N)).card = Nat.log 2 N - 1 := by
    rw [Nat.card_Icc]
    omega
  calc
    (properPrimePowers N).card ≤
        ((powerBox N).image (fun a : ℕ × ℕ => a.1 ^ a.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (powerBox N).card := Finset.card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N - 1) := by
      simp only [powerBox, Finset.card_product, hcard1, hcard2]

lemma nat_sqrt_cast_le_real_sqrt (N : ℕ) :
    (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hsq : Nat.sqrt N * Nat.sqrt N ≤ N :=
    Nat.le_sqrt.mp (le_refl (Nat.sqrt N))
  have hsqR : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hsq
  have hreal : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg N)
  have hs0 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  nlinarith

lemma nat_log_two_cast_le (N : ℕ) (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hN0 : N ≠ 0 := by omega
  have hpowNat : 2 ^ (Nat.log 2 N) ≤ N := by
    -- API? Nat.pow_log_le_self: exact base/nonzero-argument order.
    exact Nat.pow_log_le_self 2 hN0
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast hpowNat
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (Nat.log 2 N)) hpow
  -- API? Real.log_pow: log (x^n) = n * log x.
  rw [Real.log_pow] at hlog
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hl2).2
  simpa only [mul_comm] using hlog

/-- L3 with the requested exact constant, C = 1 / log 2. -/
theorem L3_real (N : ℕ) (hN : 2 ≤ N) :
    ((properPrimePowers N).card : ℝ) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) / Real.log 2 := by
  have hNat : (properPrimePowers N).card ≤ Nat.sqrt N * Nat.log 2 N :=
    (L3_integer N).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hcast : ((properPrimePowers N).card : ℝ) ≤
      (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hNat
  calc
    ((properPrimePowers N).card : ℝ) ≤
        (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := hcast
    _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) :=
      mul_le_mul (nat_sqrt_cast_le_real_sqrt N) (nat_log_two_cast_le N hN)
        (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (N : ℝ) * Real.log (N : ℝ) / Real.log 2 := by ring


end
end ModuliAux

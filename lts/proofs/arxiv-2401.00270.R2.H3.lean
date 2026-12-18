import OMAReductions.R_arxiv_2401_00270_R2

/-!
# A lower bound for prime harmonic mass in the class 3 modulo 4

Credit: @FelixDou

The elementary lemmas in the first part are from Scott D. Hughes's
chowla-shifted-primes-lean, tag v1.0.0, copyright 2026 Scott D. Hughes.
Source: https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
Licensed under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0

Changes: extracted only the definitions and lemmas used for this proof,
combined files in a local namespace, and adapted them to Lean 4.33.1.
The last part bounds the class 3 sum directly on the window, with 1/8 as
a uniform lower bound. All nonprime contributions are bounded before the
removal of the logarithmic weight.
-/

namespace BCCElementary

-- From SqTwistPlan.lean
namespace SqTwistPlan
open Finset

def MertensLam : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log x| ≤ C

def Chi4Recip : Prop :=
  ∃ L : ℝ, 2 / 3 ≤ L ∧ ∀ z : ℝ, 1 ≤ z →
    |∑ m ∈ Icc 1 ⌊z⌋₊, ((ZMod.χ₄ m : ℤ) : ℝ) / (m : ℝ) - L| ≤ 1 / z

def Chi4Log : Prop :=
  ∀ N : ℕ, |∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤ 1

def Chi4Lam : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    |∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ)| ≤ C

end SqTwistPlan

-- From Chi4Alt1386.lean
namespace Chi4Alt1386
open Finset Filter
open scoped Topology

noncomputable def c (n : ℕ) : ℝ := ((ZMod.χ₄ n : ℤ) : ℝ)

lemma c_even (k : ℕ) : c (2*k) = 0 := by
  unfold c
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  norm_num

lemma c_odd (k : ℕ) : c (2*k+1) = (-1:ℝ)^k := by
  have h := ZMod.χ₄_eq_neg_one_pow (n := 2*k+1) (by omega)
  have hd : (2*k+1)/2 = k := by omega
  simpa [c, hd] using congrArg (fun x : ℤ => (x : ℝ)) h

lemma sum_even (w : ℕ → ℝ) (k : ℕ) :
    (∑ n ∈ Icc 1 (2*k), c n * w n) =
      ∑ i ∈ range k, (-1:ℝ)^i * w (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega,
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih, sum_range_succ]
    simp only [show 2*k+1+1 = 2*(k+1) by omega, c_even, zero_mul, add_zero, c_odd]

lemma sum_all (w : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, c n * w n) =
      ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i * w (2*i+1) := by
  rcases Nat.even_or_odd N with h | h
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp h
    simpa only [show (2*k+1)/2 = k by omega] using sum_even w k
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp h
    have he := sum_even w (k+1)
    rw [show 2*(k+1) = (2*k+1)+1 by omega, sum_Icc_succ_top (by omega)] at he
    have hz : c (2*k+1+1) = 0 := by rw [show 2*k+1+1 = 2*(k+1) by omega, c_even]
    simpa [hz, show (2*k+1+1)/2 = k+1 by omega] using he

lemma alt_bounds (f : ℕ → ℝ) (hf : Antitone f) (hp : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, (-1:ℝ)^i * f i ∧
    (∑ i ∈ range n, (-1:ℝ)^i * f i) ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using hp 0
  | succ n ih =>
    have hs : (∑ i ∈ range (n+1), (-1:ℝ)^i * f i) =
        f 0 - ∑ i ∈ range n, (-1:ℝ)^i * f (i+1) := by
      rw [sum_range_succ']
      simp_rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, sum_neg_distrib]
      simp only [pow_zero, one_mul]
      ring
    rw [hs]
    have hb := ih (fun i => f (i+1)) (fun _ _ h => hf (Nat.add_le_add_right h 1))
      (fun i => hp (i+1))
    have hm := hf (show 0 ≤ 1 by omega)
    constructor <;> linarith

lemma alt_error (f : ℕ → ℝ) (hf : Antitone f) (_hp : ∀ i, 0 ≤ f i)
    {L : ℝ} (hL : Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * f i) atTop (𝓝 L))
    (n : ℕ) : |(∑ i ∈ range n, (-1:ℝ)^i * f i) - L| ≤ f n := by
  have lo := hf.alternating_series_le_tendsto hL
  have hi := hf.tendsto_le_alternating_series hL
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn
    have h0 := lo k
    have h1 := hi k
    simp only [sum_range_succ, even_two, Even.mul_right, Even.neg_pow, one_pow, one_mul] at h1
    rw [abs_le]
    constructor <;> linarith [_hp (2*k)]
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp hn
    have h0 := lo (k+1)
    have h1 := hi k
    rw [show 2*(k+1) = (2*k+1)+1 by omega, sum_range_succ] at h0
    have hs : (-1:ℝ)^(2*k+1) = -1 := by simp [pow_add, pow_mul]
    rw [hs, neg_one_mul] at h0
    rw [abs_le]
    constructor <;> linarith [_hp (2*k+1)]

end Chi4Alt1386

-- From Chi4Recip1386.lean
namespace Chi4Recip1386
open Finset Filter Chi4Alt1386
open scoped Topology

lemma recip_antitone : Antitone (fun i : ℕ => 1 / (2*(i:ℝ)+1)) := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hij) 1

lemma recip_sum (N : ℕ) :
    (∑ m ∈ Icc 1 N, ((ZMod.χ₄ m : ℤ) : ℝ) / (m:ℝ)) =
      ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i / (2*(i:ℝ)+1) := by
  simpa [c, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul] using
    sum_all (fun m => (m:ℝ)⁻¹) N

theorem main : SqTwistPlan.Chi4Recip := by
  refine ⟨Real.pi/4, ?_, ?_⟩
  · linarith [Real.pi_gt_three]
  intro z hz
  rw [recip_sum]
  have herr := alt_error (fun i : ℕ => 1/(2*(i:ℝ)+1)) recip_antitone
    (fun _ => by positivity) (L := Real.pi/4)
    (by simpa [div_eq_mul_inv] using Real.tendsto_sum_pi_div_four) ((⌊z⌋₊+1)/2)
  simp only [mul_one_div] at herr
  refine herr.trans ?_
  apply one_div_le_one_div_of_le (by linarith)
  have hnat : ⌊z⌋₊+1 ≤ 2*((⌊z⌋₊+1)/2)+1 := by omega
  have hc : (⌊z⌋₊:ℝ)+1 ≤ 2*(((⌊z⌋₊+1)/2:ℕ):ℝ)+1 := by exact_mod_cast hnat
  exact (Nat.lt_floor_add_one z).le.trans hc

end Chi4Recip1386

-- From Chi4Log1386.lean
namespace Chi4Log1386
open Finset Chi4Alt1386

noncomputable def f (i : ℕ) : ℝ := Real.log (2*(i:ℝ)+3)/(2*(i:ℝ)+3)

lemma f_nonneg (i : ℕ) : 0 ≤ f i := by
  apply div_nonneg
  · apply Real.log_nonneg
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · positivity

lemma f_antitone : Antitone f := by
  have he : Real.exp 1 ≤ (3:ℝ) := by linarith [Real.exp_one_lt_d9]
  intro i j hij
  apply Real.log_div_self_antitoneOn
  · change Real.exp 1 ≤ 2*(i:ℝ)+3
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · change Real.exp 1 ≤ 2*(j:ℝ)+3
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hij) 3

lemma reindex (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * Real.log n / (n:ℝ)) =
    ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i *
      (Real.log (2*(i:ℝ)+1)/(2*(i:ℝ)+1)) := by
  simpa [c, Nat.cast_add, Nat.cast_mul, mul_div_assoc] using
    sum_all (fun n => Real.log n / (n:ℝ)) N

lemma tail (k : ℕ) :
    (∑ i ∈ range (k+1), (-1:ℝ)^i * (Real.log (2*(i:ℝ)+1)/(2*(i:ℝ)+1))) =
      -(∑ i ∈ range k, (-1:ℝ)^i * f i) := by
  rw [sum_range_succ']
  norm_num only [Nat.cast_zero, mul_zero, zero_add, Real.log_one, zero_div, mul_zero,
    add_zero]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.cast_add, Nat.cast_one, pow_succ, f]
  rw [show 2*((i:ℝ)+1)+1 = 2*(i:ℝ)+3 by ring]
  ring

theorem main : SqTwistPlan.Chi4Log := by
  intro N
  rw [reindex]
  generalize (N+1)/2 = k
  cases k with
  | zero => simp
  | succ k =>
    rw [tail, abs_neg]
    have hb := alt_bounds f f_antitone f_nonneg k
    rw [abs_of_nonneg hb.1]
    refine hb.2.trans ?_
    unfold f
    norm_num only [Nat.cast_zero, mul_zero, zero_add]
    exact (div_le_one (by norm_num)).mpr (Real.log_le_self (by norm_num))

end Chi4Log1386

-- From Chi4Lam1386.lean
namespace Chi4Lam1386
open Finset Chi4Alt1386

lemma c_mul (d m : ℕ) : c (d*m) = c d * c m := by
  unfold c
  rw [Nat.cast_mul, map_mul, Int.cast_mul]

lemma c_abs (d : ℕ) : |c d| ≤ 1 := by
  unfold c
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

noncomputable def a : ArithmeticFunction ℝ :=
  ⟨fun n => c n * ArithmeticFunction.vonMangoldt n / (n:ℝ), by simp⟩
noncomputable def b : ArithmeticFunction ℝ :=
  ⟨fun n => c n / (n:ℝ), by simp⟩

lemma conv (n : ℕ) : (a*b) n = c n * Real.log n / (n:ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc
    (∑ z ∈ n.divisorsAntidiagonal, a z.1 * b z.2) =
        ∑ z ∈ n.divisorsAntidiagonal, (c n / (n:ℝ)) * ArithmeticFunction.vonMangoldt z.1 := by
      apply sum_congr rfl
      intro z hz
      have hp := (Nat.mem_divisorsAntidiagonal.mp hz).1
      change (c z.1 * ArithmeticFunction.vonMangoldt z.1 / (z.1:ℝ)) * (c z.2 / (z.2:ℝ)) = _
      rw [← hp, c_mul, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = c n / (n:ℝ) * Real.log n := by
      rw [← mul_sum, Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.vonMangoldt d),
        ArithmeticFunction.vonMangoldt_sum]
    _ = _ := by ring

lemma icc_eq_ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  simpa using Icc_add_one_left_eq_Ioc (0:ℕ) N

lemma conv_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)) =
      ∑ d ∈ Icc 1 N, a d * ∑ m ∈ Icc 1 (N/d), b m := by
  simp_rw [icc_eq_ioc]
  rw [← ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  exact sum_congr rfl (fun n _ => (conv n).symm)

lemma error_bound (L : ℝ)
    (hrec : ∀ z : ℝ, 1 ≤ z → |∑ m ∈ Icc 1 ⌊z⌋₊, c m / (m:ℝ) - L| ≤ 1/z)
    (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)| ≤ Real.log 4 + 4 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ ∑ d ∈ Icc 1 N, |a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d / (N:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd1 := (mem_Icc.mp hd).1
      have hdN := (mem_Icc.mp hd).2
      have hdr : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hdNr : (d:ℝ) ≤ N := by exact_mod_cast hdN
      have hz : 1 ≤ (N:ℝ)/(d:ℝ) := (one_le_div hdr).mpr hdNr
      have hr := hrec ((N:ℝ)/(d:ℝ)) hz
      rw [Nat.floor_div_natCast, Nat.floor_natCast, one_div_div] at hr
      change |(∑ m ∈ Icc 1 (N/d), b m) - L| ≤ (d:ℝ)/(N:ℝ) at hr
      have ha : |a d| ≤ ArithmeticFunction.vonMangoldt d / (d:ℝ) := by
        change |c d * ArithmeticFunction.vonMangoldt d / (d:ℝ)| ≤ _
        rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_pos hdr]
        exact div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_right (c_abs d) ArithmeticFunction.vonMangoldt_nonneg)
          hdr.le
      rw [abs_mul]
      calc
        _ ≤ (ArithmeticFunction.vonMangoldt d / (d:ℝ)) * ((d:ℝ)/(N:ℝ)) :=
          mul_le_mul ha hr (abs_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdr.le)
        _ = _ := by field_simp [ne_of_gt hdr, ne_of_gt hNr]
    _ = Chebyshev.psi (N:ℝ) / (N:ℝ) := by
      rw [← sum_div]
      congr 1
      simp only [Chebyshev.psi, Nat.floor_natCast, icc_eq_ioc]
    _ ≤ Real.log 4 + 4 := by
      apply (div_le_iff₀ hNr).mpr
      exact Chebyshev.psi_le_const_mul_self hNr.le

theorem main (hrec : SqTwistPlan.Chi4Recip) (hlog : SqTwistPlan.Chi4Log) :
    SqTwistPlan.Chi4Lam := by
  obtain ⟨L,hL,hrec⟩ := hrec
  have hLp : 0 < L := by linarith
  have hK : 0 ≤ Real.log 4 + 4 := by positivity
  refine ⟨(3/2:ℝ)*(5+Real.log 4), by positivity, ?_⟩
  intro N
  by_cases hN : N = 0
  · subst N
    simp
    positivity
  have hN1 : 1 ≤ N := by omega
  have he := error_bound L hrec N hN1
  have ht := hlog N
  change |∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)| ≤ 1 at ht
  let S := ∑ n ∈ Icc 1 N, a n
  let E := ∑ d ∈ Icc 1 N, a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)
  have hid : L*S = (∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)) - E := by
    rw [conv_sum]
    dsimp [S,E]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    ring
  have hb : L*|S| ≤ 5+Real.log 4 := by
    rw [← abs_of_pos hLp, ← abs_mul, hid]
    exact (abs_sub _ _).trans (by dsimp [E]; linarith)
  have hs : 0 ≤ |S| := abs_nonneg S
  change |S| ≤ _
  have hlow := mul_le_mul_of_nonneg_right hL hs
  nlinarith [hlow]

end Chi4Lam1386

-- From Opus1387Mertens.lean
namespace Opus1387M

open Finset ArithmeticFunction

/-- `log N! = ∑_{0 < n ≤ N} Λ(n) ⌊N/n⌋`. -/
lemma log_factorial_eq (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N / n : ℕ) : ℝ) := by
  have hf (n : ℕ) : ∑ k ∈ Ioc 0 n, Real.log k = Real.log n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_ne_zero n)), add_comm]
  rw [← hf, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  simp [ArithmeticFunction.log_apply]

/-- `log N! ≤ N log N`. -/
lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [← Real.log_pow]
  exact Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow N)

/-- `N log N − N ≤ log N!` for `N ≥ 1`. -/
lemma log_factorial_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  have ha : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ)) ha.le N
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h'
  linarith

/-- The two sides of the sandwich: `N S(N) − ψ(N) ≤ log N! ≤ N S(N)`. -/
lemma sandwich (N : ℕ) :
    (N : ℝ) * (∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ)) - ∑ n ∈ Ioc 0 N, vonMangoldt n ≤
        Real.log (N.factorial : ℝ) ∧
      Real.log (N.factorial : ℝ) ≤ (N : ℝ) * ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) := by
  have hI : Icc 1 N = Ioc 0 N := by
    ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [log_factorial_eq, hI, mul_sum, ← sum_sub_distrib]
  constructor
  · apply sum_le_sum
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hL : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    -- N/n − 1 ≤ ⌊N/n⌋
    have hdiv : N < (N / n + 1) * n := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hn0
    have hr : (N : ℝ) < ((N / n : ℕ) + 1 : ℝ) * n := by exact_mod_cast hdiv
    have hr' : (N : ℝ) / n ≤ (N / n : ℕ) + 1 := ((div_lt_iff₀ hnR).2 hr).le
    have e : (N : ℝ) * (vonMangoldt n / n) - vonMangoldt n = vonMangoldt n * ((N : ℝ) / n - 1) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hL
  · apply sum_le_sum
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hL : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hle : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
    have e : (N : ℝ) * (vonMangoldt n / n) = vonMangoldt n * ((N : ℝ) / n) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hle hL

/-- `log N − 1 ≤ S(N) ≤ log N + log 4 + 4` for natural `N ≥ 1`. -/
lemma nat_bounds (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) ∧
      ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) ≤ Real.log N + (Real.log 4 + 4) := by
  have ha : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := sandwich N
  have hU := log_factorial_le N
  have hL := log_factorial_ge N hN
  have hpsi : ∑ n ∈ Ioc 0 N, vonMangoldt n ≤ (Real.log 4 + 4) * N := by
    have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) ha.le
    simpa [Chebyshev.psi, Nat.floor_natCast] using h
  set S := ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) with hS
  constructor
  · -- N (log N − 1) ≤ log N! ≤ N S
    have : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * S := by nlinarith
    exact le_of_mul_le_mul_left this ha
  · -- N S ≤ log N! + ψ(N) ≤ N log N + (log 4 + 4) N
    have : (N : ℝ) * S ≤ (N : ℝ) * (Real.log N + (Real.log 4 + 4)) := by nlinarith
    exact le_of_mul_le_mul_left this ha

/-- The frozen statement, with `C = 6`. -/
theorem mertensLam : SqTwistPlan.MertensLam := by
  refine ⟨6, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  set N := ⌊x⌋₊ with hN
  have ha : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hlo, hhi⟩ := nat_bounds N hN1
  have hlog1 : Real.log N ≤ Real.log x := Real.log_le_log ha hnx
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl4 : Real.log 4 < 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  rw [abs_le]
  constructor <;> linarith

end Opus1387M

-- From Opus1387OneMod.lean
namespace Opus1387F

open Finset ArithmeticFunction

/-- The values of `χ₄`, cast to `ℝ`, lie in `[-1, 1]`. -/
lemma chi_bounds (n : ℕ) : -1 ≤ ((ZMod.χ₄ n : ℤ) : ℝ) ∧ ((ZMod.χ₄ n : ℤ) : ℝ) ≤ 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

/-- The non-prime part of `∑ Λ(n)/n` is bounded, uniformly over finite sets. -/
lemma tail_bound : ∃ E : ℝ, 0 ≤ E ∧ ∀ s : Finset ℕ,
    ∑ n ∈ s, (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) ≤ E := by
  have hsum := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) 0
  have heq : (fun n : ℕ => (if n.Prime then 0 else vonMangoldt.residueClass (0 : ZMod 1) n) / (n : ℝ)) =
      fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) := by
    funext n
    have hmem : n ∈ {m : ℕ | (m : ZMod 1) = 0} := Subsingleton.elim _ _
    have h1 : vonMangoldt.residueClass (0 : ZMod 1) n = vonMangoldt n :=
      Set.indicator_of_mem hmem _
    rw [h1]
  rw [heq] at hsum
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) := by
    intro n
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg
  refine ⟨∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) / (n : ℝ), tsum_nonneg hnn, fun s => ?_⟩
  exact hsum.sum_le_tsum s (fun n _ => hnn n)

end Opus1387F

end BCCElementary

open BCCElementary

namespace BCC.Band
open Finset Filter ArithmeticFunction

noncomputable def wt (n : ℕ) : ℝ :=
  vonMangoldt n / (n:ℝ) - ((ZMod.χ₄ n : ℤ) : ℝ) * vonMangoldt n / (n:ℝ)

noncomputable def rem (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / (n:ℝ)

noncomputable def eligible (n : ℕ) : ℝ :=
  if n.Prime then (if n % 4 = 3 then (1:ℝ)/n else 0) else 0

lemma wt_upper {n : ℕ} (hn : 2 < n) {t : ℝ} (hu : (n:ℝ) ≤ Real.exp (2*t)) :
    wt n ≤ 4*t * eligible n + 2 * rem n := by
  unfold wt eligible rem
  by_cases hp : n.Prime
  · have hn2 : n % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
    rw [if_pos hp, if_pos hp, vonMangoldt_apply_prime hp]
    rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, if_neg (by omega : ¬n%4 = 3)]
      simp
    · rw [ZMod.χ₄_nat_three_mod_four h, if_pos h]
      have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hl := (Real.log_le_iff_le_exp hn0).mpr hu
      push_cast
      field_simp
      linarith
  · rw [if_neg hp, if_neg hp, mul_zero, zero_add, mul_div_assoc]
    have ha := (Opus1387F.chi_bounds n).1
    have hb : 0 ≤ vonMangoldt n / (n:ℝ) := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    nlinarith

lemma wt_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |(∑ n ∈ Icc 1 ⌊Real.exp t⌋₊, wt n) - t| ≤ C := by
  obtain ⟨C, hC, hc⟩ := Opus1387M.mertensLam
  obtain ⟨D, hD, hd⟩ := Chi4Lam1386.main Chi4Recip1386.main Chi4Log1386.main
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro t ht
  have h := hc (Real.exp t) (Real.one_le_exp_iff.mpr ht)
  rw [Real.log_exp] at h
  simp only [wt, sum_sub_distrib]
  rw [sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add h (hd _))

theorem h3 : OMA.R_arxiv_2401_00270_R2.H3 := by
  obtain ⟨C, hC, hc⟩ := wt_bound
  obtain ⟨E, hE, he⟩ := Opus1387F.tail_bound
  refine ⟨1/8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*(C+E))] with t ht hbig
  let U := Icc 1 ⌊Real.exp (2*t)⌋₊
  let V := Icc 1 ⌊Real.exp t⌋₊
  let s := U \ V
  have hsub : V ⊆ U := Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))
  have hlo := abs_le.mp (hc (2*t) (by linarith))
  have hhi := abs_le.mp (hc t (by linarith))
  have hmain : t - 2*C ≤ ∑ n ∈ s, wt n := by
    dsimp only [s]
    rw [sum_sdiff_eq_sub hsub]
    dsimp only [U,V]
    linarith only [hlo.1, hhi.2]
  have hs (n : ℕ) (hn : n ∈ s) : 2 < n ∧ (n:ℝ) ≤ Real.exp (2*t) := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hn
    obtain ⟨h3,h4⟩ := mem_Icc.mp h1
    have h5 : ⌊Real.exp t⌋₊ < n := lt_of_not_ge fun h => h2 (mem_Icc.mpr ⟨h3,h⟩)
    have h6 : 2 ≤ ⌊Real.exp t⌋₊ := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp t])
    exact ⟨h6.trans_lt h5, (Nat.le_floor_iff (Real.exp_pos _).le).mp h4⟩
  have hmajor := hmain.trans (sum_le_sum fun n hn => wt_upper (hs n hn).1 (hs n hn).2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hmajor
  have hrem : ∑ n ∈ s, rem n ≤ E := he s
  have heq : s.filter Nat.Prime =
      (range (⌊Real.exp (2*t)⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ Real.exp t < (q:ℝ)) := by
    apply Finset.ext
    intro q
    rw [mem_filter, mem_filter, mem_range, ← Nat.floor_lt (Real.exp_pos t).le]
    dsimp only [s, U, V]
    rw [Finset.mem_sdiff, mem_Icc, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_,_⟩,_⟩,hp⟩
      exact ⟨by omega, hp, by omega⟩
    · rintro ⟨_,hp,_⟩
      have hq := hp.pos
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩,hp⟩
  rw [← heq, sum_filter]
  change 1 / 8 ≤ ∑ n ∈ s, eligible n
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 4*t)
  linarith only [hbig,hmajor,hrem]

end BCC.Band



theorem OMA.solution : OMA.R_arxiv_2401_00270_R2.H3 := BCC.Band.h3

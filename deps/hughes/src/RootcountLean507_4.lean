import RootcountLean507_3
import RootcountN
import RCCoreDefs
import RCFiberEstimate
import RootcountDefs
import RCOrderedC
import RCSwapDefs
import RootcountC
open scoped BigOperators

section CopiedNb430Weight

/-!
N(b), part 1 (node n19): the Möbius expansion of `primeWeight`.

For `u ≠ 0`, `primeWeight u S = ∑ l ∈ u.divisors, gS S l`, where
`gS S l = μ(l)/l` if `gcd(l,S) = 1` and `0` otherwise.

Proof: `WS S u = ∏_{p ∣ u} (if p ∣ S then 1 else 1 - 1/p)` and `GS S * ζ` are both
multiplicative, and they agree on prime powers: at `p^(k+1)` the divisor sum is
`1 + GS(p) = 1 - [p ∤ S]/p`, since `μ(p^j) = 0` for `j ≥ 2`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Rootcount

/-- `μ(l)/l` on `l` coprime to `S`, and `0` otherwise. -/
noncomputable def gS (S l : ℕ) : ℝ := if Nat.Coprime l S then (μ l : ℝ) / l else 0

lemma gS_zero (S : ℕ) : gS S 0 = 0 := by
  simp [gS]

lemma abs_gS_le (S l : ℕ) : |gS S l| ≤ 1 / (l : ℝ) := by
  unfold gS
  split_ifs
  · rw [abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg l)
    exact_mod_cast abs_moebius_le_one
  · simp

/-- `l ↦ [gcd(l,S)=1]/l` as an arithmetic function. -/
noncomputable def hS (S : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun l => if Nat.Coprime l S then 1 / (l : ℝ) else 0, by simp⟩

lemma hS_apply (S l : ℕ) : hS S l = if Nat.Coprime l S then 1 / (l : ℝ) else 0 := rfl

lemma hS_mult (S : ℕ) : (hS S).IsMultiplicative := by
  refine ⟨by simp [hS_apply], ?_⟩
  intro m n _
  rw [hS_apply, hS_apply, hS_apply]
  by_cases hm : Nat.Coprime m S
  · by_cases hn : Nat.Coprime n S
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩), if_pos hm, if_pos hn, Nat.cast_mul,
        one_div_mul_one_div]
    · rw [if_neg (fun h => hn (Nat.coprime_mul_iff_left.mp h).2), if_neg hn, mul_zero]
  · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), if_neg hm, zero_mul]

/-- The Möbius weight as an arithmetic function. -/
noncomputable def GS (S : ℕ) : ArithmeticFunction ℝ := pmul (μ : ArithmeticFunction ℝ) (hS S)

lemma GS_apply (S l : ℕ) : GS S l = gS S l := by
  simp only [GS, pmul_apply, intCoe_apply, hS_apply, gS]
  split_ifs <;> ring

lemma GS_mult (S : ℕ) : (GS S).IsMultiplicative :=
  (isMultiplicative_moebius.intCast).pmul (hS_mult S)

/-- `n ↦ ∏_{p ∣ n} (if p ∣ S then 1 else 1 - 1/p)` as a multiplicative arithmetic function. -/
noncomputable def WS (S : ℕ) : ArithmeticFunction ℝ :=
  prodPrimeFactors (fun p => if p ∣ S then (1 : ℝ) else 1 - 1 / (p : ℝ))

lemma WS_apply (S u : ℕ) (hu : u ≠ 0) : WS S u = primeWeight u S := by
  rw [WS, prodPrimeFactors_apply hu, primeWeight, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p ∣ S <;> simp [h]

lemma WS_mult (S : ℕ) : (WS S).IsMultiplicative := IsMultiplicative.prodPrimeFactors _

lemma WS_eq (S : ℕ) : WS S = GS S * (ζ : ArithmeticFunction ℝ) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers (WS S) (WS_mult S) _
    ((GS_mult S).mul isMultiplicative_zeta.natCast)]
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rcases i with _ | k
  · simp [WS, (GS_mult S).map_one]
  · rw [WS, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, Finset.prod_singleton]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : ∑ x ∈ range k, GS S (p ^ (x + 1 + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [GS, pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega)]
      simp
    rw [hz, zero_add, pow_zero, (GS_mult S).map_one, zero_add, pow_one, GS_apply, gS,
      moebius_apply_prime hp]
    by_cases h : p ∣ S
    · have hc : ¬ p.Coprime S := fun hc => (hp.coprime_iff_not_dvd.mp hc) h
      rw [if_pos h, if_neg hc, zero_add]
    · have hc : p.Coprime S := hp.coprime_iff_not_dvd.mpr h
      rw [if_neg h, if_pos hc]
      push_cast
      ring

/-- The Möbius expansion of `primeWeight`. -/
theorem primeWeight_eq_sum (S u : ℕ) (hu : u ≠ 0) :
    primeWeight u S = ∑ l ∈ u.divisors, gS S l := by
  rw [← WS_apply S u hu, WS_eq, coe_mul_zeta_apply]
  exact Finset.sum_congr rfl (fun l _ => GS_apply S l)

end Rootcount

end CopiedNb430Weight

section CopiedNb430Const

/-!
N(b), part 2 (node n19): the constant and the tail.

`∑' l, gS S l / l = 1 / (slFactor S * (π^2/6))` for `S ≠ 0`, from
`DirichletCharacter.LSeries.mul_mu_eq_one` for the trivial character `χ₀` mod `S`
(`L(χ₀,2) L(χ₀ μ,2) = 1`), `DirichletCharacter.LFunction_eq_LSeries`,
`DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`
(`L(χ₀,2) = ∏_{p ∣ S} (1 - p^{-2}) ζ(2)`) and `riemannZeta_two`.
Tail: `|∑' l, gS S l / l - ∑_{l ≤ N} gS S l / l| ≤ 2/(N+1)` from `sum_Ioo_inv_sq_le`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

namespace Rootcount

lemma gS_div_abs_le (S l : ℕ) : |gS S l / l| ≤ 1 / (l : ℝ) ^ 2 := by
  rw [abs_div, Nat.abs_cast]
  calc |gS S l| / l ≤ (1 / l) / l :=
        div_le_div_of_nonneg_right (abs_gS_le S l) (Nat.cast_nonneg l)
    _ = 1 / (l : ℝ) ^ 2 := by rw [div_div, sq]

lemma summable_gS (S : ℕ) : Summable (fun l : ℕ => gS S l / l) := by
  apply Summable.of_norm_bounded (g := fun l : ℕ => 1 / (l : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  intro l
  rw [Real.norm_eq_abs]
  exact gS_div_abs_le S l

lemma slFactor_pos (S : ℕ) : 0 < slFactor S := by
  unfold slFactor
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  linarith

lemma cpow_two_nat (x : ℂ) : x ^ (2 : ℂ) = x ^ (2 : ℕ) := by
  exact_mod_cast Complex.cpow_natCast x 2

theorem tsum_gS (S : ℕ) [NeZero S] :
    ∑' l : ℕ, gS S l / l = 1 / (slFactor S * (Real.pi ^ 2 / 6)) := by
  have hre : 1 < (2 : ℂ).re := by norm_num
  have h1 := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ S) hre
  have h2 : LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ S) (n : ZMod S)) 2 =
      ((slFactor S : ℝ) : ℂ) * ((Real.pi : ℂ) ^ 2 / 6) := by
    rw [← DirichletCharacter.LFunction_eq_LSeries _ hre]
    have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := S) (s := 2)
      (by norm_num)
    rw [show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ S) 2 =
      (∏ p ∈ S.primeFactors, (1 - (p : ℂ) ^ (-(2 : ℂ)))) * riemannZeta 2 from h,
      riemannZeta_two]
    congr 1
    unfold slFactor
    push_cast
    apply Finset.prod_congr rfl
    intro p _
    rw [Complex.cpow_neg, cpow_two_nat]
  have h3 : LSeries ((fun n : ℕ => (1 : DirichletCharacter ℂ S) (n : ZMod S)) *
      fun n : ℕ => ((μ n : ℤ) : ℂ)) 2 =
      ((∑' l : ℕ, gS S l / l : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    funext n
    rw [LSeries.term_def]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [gS_zero]
    · rw [if_neg hn, Pi.mul_apply, cpow_two_nat]
      unfold gS
      by_cases hc : Nat.Coprime n S
      · rw [if_pos hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n S).mpr hc)]
        push_cast
        ring
      · rw [if_neg hc, MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n S).mp h))]
        simp
  rw [h2, h3] at h1
  have hsl := slFactor_pos S
  have key : (∑' l : ℕ, gS S l / l) * (slFactor S * (Real.pi ^ 2 / 6)) = 1 := by
    apply Complex.ofReal_injective
    push_cast at h1 ⊢
    linear_combination h1
  have hpos : 0 < slFactor S * (Real.pi ^ 2 / 6) := by positivity
  rw [eq_div_iff hpos.ne']
  exact key

/-- `∑_{i < n} 1/(i+N+1)^2 ≤ 2/(N+1)`. -/
lemma sum_shift_inv_sq_le (N n : ℕ) :
    ∑ i ∈ range n, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2 ≤ 2 / ((N : ℝ) + 1) := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) N (N + 1 + n)
  rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_eq_sum_range] at h
  have e : N + 1 + n - (N + 1) = n := by omega
  rw [e] at h
  calc ∑ i ∈ range n, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2
      = ∑ k ∈ range n, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [one_div, add_comm k (N + 1)]
    _ ≤ 2 / ((N : ℝ) + 1) := h

/-- The tail of the constant series past `N`. -/
theorem tail_gS_le (S N : ℕ) :
    |∑' l : ℕ, gS S l / l - ∑ l ∈ range (N + 1), gS S l / l| ≤ 2 / ((N : ℝ) + 1) := by
  have hs := summable_gS S
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  have hshift : Summable (fun i : ℕ => gS S (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ)) :=
    (summable_nat_add_iff (N + 1)).mpr hs
  have hdiff : ∑' l : ℕ, gS S l / l - ∑ l ∈ range (N + 1), gS S l / l =
      ∑' i : ℕ, gS S (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ) := by
    rw [← hsplit]
    ring
  rw [hdiff]
  have hb : Summable (fun i : ℕ => 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun l : ℕ => 1 / (l : ℝ) ^ 2) (N + 1)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  calc |∑' i : ℕ, gS S (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ)|
      ≤ ∑' i : ℕ, |gS S (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ)| := by
        have := norm_tsum_le_tsum_norm hshift.norm
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' i : ℕ, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2 :=
        Summable.tsum_le_tsum (fun i => gS_div_abs_le S (i + (N + 1))) hshift.abs hb
    _ ≤ 2 / ((N : ℝ) + 1) :=
        Real.tsum_le_of_sum_range_le (fun i => by positivity) (fun n => sum_shift_inv_sq_le N n)

end Rootcount

end CopiedNb430Const

section CopiedNb430Count

/-!
N(b), part 3 (node n19): counting one residue class in a real window.

If every element of `T` lies in `[x, y]` and is `≡ v (mod m)`, and every `w` with
`x < w < y`, `w ≡ v (mod m)` lies in `T`, then `|#T - (y - x)/m| ≤ 2`.
From `Nat.Ico_filter_modEq_card` on `[⌈x⌉₊, ⌊y⌋₊ + 1)` and `[⌊x⌋₊ + 1, ⌈y⌉₊)`.
-/

open Finset

namespace Rootcount

lemma ico_count_bounds (m : ℕ) (hm : 0 < m) (v a b : ℕ) :
    ((b : ℝ) - a) / m - 1 ≤ (#{w ∈ Ico a b | w ≡ v [MOD m]} : ℝ) ∧
    (a ≤ b → (#{w ∈ Ico a b | w ≡ v [MOD m]} : ℝ) ≤ ((b : ℝ) - a) / m + 1) := by
  have h := Nat.Ico_filter_modEq_card a b hm v
  set c := #{w ∈ Ico a b | w ≡ v [MOD m]} with hc
  set p : ℚ := ((b : ℚ) - v) / m with hp
  set q : ℚ := ((a : ℚ) - v) / m with hq
  have hpq : p - q = ((b : ℚ) - a) / m := by rw [hp, hq]; ring
  have hp1 : (⌈p⌉ : ℚ) < p + 1 := Int.ceil_lt_add_one p
  have hp2 : p ≤ ⌈p⌉ := Int.le_ceil p
  have hq1 : (⌈q⌉ : ℚ) < q + 1 := Int.ceil_lt_add_one q
  have hq2 : q ≤ ⌈q⌉ := Int.le_ceil q
  have hcq : (c : ℚ) = max ((⌈p⌉ : ℚ) - ⌈q⌉) 0 := by
    have e : ((c : ℤ) : ℚ) = ((max (⌈p⌉ - ⌈q⌉) 0 : ℤ) : ℚ) := by rw [h]
    push_cast at e
    exact e
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  constructor
  · have e : ((b : ℚ) - a) / m - 1 ≤ (c : ℚ) := by
      rw [hcq]
      apply le_trans _ (le_max_left _ _)
      rw [← hpq]
      linarith
    have e2 := (Rat.cast_le (K := ℝ)).mpr e
    push_cast at e2
    exact e2
  · intro hab
    have e : (c : ℚ) ≤ ((b : ℚ) - a) / m + 1 := by
      rw [hcq]
      apply max_le
      · rw [← hpq]
        linarith
      · have hba : (0 : ℚ) ≤ (b : ℚ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
        have : (0 : ℚ) ≤ ((b : ℚ) - a) / m := div_nonneg hba hm'.le
        linarith
    have e2 := (Rat.cast_le (K := ℝ)).mpr e
    push_cast at e2
    exact e2

theorem count_window (m : ℕ) (hm : 0 < m) (v : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (T : Finset ℕ)
    (h1 : ∀ w ∈ T, x ≤ (w : ℝ) ∧ (w : ℝ) ≤ y ∧ w ≡ v [MOD m])
    (h2 : ∀ w : ℕ, x < (w : ℝ) → (w : ℝ) < y → w ≡ v [MOD m] → w ∈ T) :
    |(T.card : ℝ) - (y - x) / m| ≤ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_sub_le_iff]
  constructor
  · -- upper bound
    have hsub : T ⊆ {w ∈ Ico ⌈x⌉₊ (⌊y⌋₊ + 1) | w ≡ v [MOD m]} := by
      intro w hw
      obtain ⟨h1x, h1y, h1v⟩ := h1 w hw
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.ceil_le.mpr h1x, Nat.lt_succ_of_le (Nat.le_floor h1y)⟩, h1v⟩
    have hab : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      linarith [Nat.lt_floor_add_one y]
    have hc := (ico_count_bounds m hm v ⌈x⌉₊ (⌊y⌋₊ + 1)).2 hab
    have hcard : (T.card : ℝ) ≤ (#{w ∈ Ico ⌈x⌉₊ (⌊y⌋₊ + 1) | w ≡ v [MOD m]} : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (le_trans hx hxy)
    have hce : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have key : (((⌊y⌋₊ + 1 : ℕ) : ℝ) - (⌈x⌉₊ : ℝ)) / m ≤ (y - x) / m + 1 := by
      rw [div_le_iff₀ hm0]
      have e : ((y - x) / m + 1) * m = (y - x) + m := by field_simp
      rw [e]
      push_cast
      linarith
    linarith
  · -- lower bound
    by_cases hab : ⌊x⌋₊ + 1 ≤ ⌈y⌉₊
    · have hsub : {w ∈ Ico (⌊x⌋₊ + 1) ⌈y⌉₊ | w ≡ v [MOD m]} ⊆ T := by
        intro w hw
        rw [Finset.mem_filter, Finset.mem_Ico] at hw
        obtain ⟨⟨hw1, hw2⟩, hwv⟩ := hw
        refine h2 w ?_ (Nat.lt_ceil.mp hw2) hwv
        have e : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast hw1
        push_cast at e
        linarith [Nat.lt_floor_add_one x]
      have hc := (ico_count_bounds m hm v (⌊x⌋₊ + 1) ⌈y⌉₊).1
      have hcard : (#{w ∈ Ico (⌊x⌋₊ + 1) ⌈y⌉₊ | w ≡ v [MOD m]} : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      have hce : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
      have key : (y - x) / m - 1 ≤ (((⌈y⌉₊ : ℕ) : ℝ) - ((⌊x⌋₊ + 1 : ℕ) : ℝ)) / m := by
        rw [le_div_iff₀ hm0]
        have e : ((y - x) / m - 1) * m = (y - x) - m := by field_simp
        rw [e]
        push_cast
        linarith
      linarith
    · rw [not_le] at hab
      have h3 : (⌈y⌉₊ : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp hab
      have hyx : y ≤ x := le_trans (Nat.le_ceil y) (le_trans h3 (Nat.floor_le hx))
      have e : (y - x) / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le
      have e2 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      linarith

end Rootcount

end CopiedNb430Count

section CopiedNb430Main

/-!
N(b) (node n19, `Rootcount.Nb`), with the explicit constant `C = 10`.

Let `N = ⌊16A⌋₊`, `L = A(b-a)`, `U` the summation set of `progressionSum`, `n_l = #{u ∈ U : l ∣ u}`.
1. `progressionSum = ∑_{l ≤ N} gS S l · n_l` (Möbius expansion `primeWeight_eq_sum`, swap).
2. For `l ≥ 1` coprime to `S`: `|n_l - L/(lS)| ≤ 2` (`u = l w`, `w ≡ u0 l⁻¹ mod S`,
 `w ∈ (aA/l, bA/l)` or its closure; `count_window`).
3. `∑' l, gS S l / l = 1/(slFactor S · π²/6)` (`tsum_gS`), so the main term is `(L/S) ∑' gS/l`.
4. `|E| ≤ 2 ∑_{l ≤ N} 1/l + (L/S) · 2/(N+1) ≤ 2(1 + log N) + 2 ≤ 10 log(2A)`.
-/

open ArithmeticFunction Finset

namespace Rootcount

/-- Swap: `∑_{u ∈ U} primeWeight u S = ∑_{l ≤ N} gS S l · #{u ∈ U : l ∣ u}` for `U ⊆ [1, N]`. -/
lemma swap_sum (S N : ℕ) (U : Finset ℕ) (hU : ∀ u ∈ U, 1 ≤ u ∧ u ≤ N) :
    ∑ u ∈ U, primeWeight u S =
      ∑ l ∈ range (N + 1), gS S l * ((U.filter (fun u => l ∣ u)).card : ℝ) := by
  calc ∑ u ∈ U, primeWeight u S
      = ∑ u ∈ U, ∑ l ∈ range (N + 1), if l ∣ u then gS S l else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        obtain ⟨hu1, huN⟩ := hU u hu
        rw [primeWeight_eq_sum S u (by omega), ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext l
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hl, -⟩
          have := Nat.le_of_dvd (by omega) hl
          exact ⟨by omega, hl⟩
        · rintro ⟨-, hl⟩
          exact ⟨hl, by omega⟩
    _ = ∑ l ∈ range (N + 1), ∑ u ∈ U, if l ∣ u then gS S l else 0 := Finset.sum_comm
    _ = ∑ l ∈ range (N + 1), gS S l * ((U.filter (fun u => l ∣ u)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The multiples of `l` in the summation set: within 2 of `A(b-a)/(lS)`. -/
lemma count_l (A : ℝ) (hA : 2 ≤ A) (S : ℕ) [NeZero S] (u0 : ZMod S) (a b : ℝ) (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 16) (I : Set ℝ) (hI1 : Set.Ioo a b ⊆ I) (hI2 : I ⊆ Set.Icc a b)
    (U : Finset ℕ)
    (hU : ∀ u, u ∈ U ↔ (u ∈ Finset.Icc 1 ⌊16 * A⌋₊ ∧ ((u : ZMod S) = u0 ∧ (u : ℝ) / A ∈ I)))
    (l : ℕ) (hl : 1 ≤ l) (hlS : Nat.Coprime l S) :
    |((U.filter (fun u => l ∣ u)).card : ℝ) - A * (b - a) / (l * S)| ≤ 2 := by
  have hA0 : 0 < A := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hS0 : 0 < S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hS0' : (0 : ℝ) < S := by exact_mod_cast hS0
  set V := U.filter (fun u => l ∣ u) with hV
  set T := V.image (fun u => u / l) with hT
  have hinj : Set.InjOn (fun u => u / l) (V : Set ℕ) := by
    intro u hu u' hu' huu
    rw [hV, Finset.coe_filter, Set.mem_setOf_eq] at hu hu'
    have e1 := Nat.div_mul_cancel hu.2
    have e2 := Nat.div_mul_cancel hu'.2
    simp only at huu
    rw [← e1, ← e2, huu]
  have hcardT : T.card = V.card := Finset.card_image_of_injOn hinj
  set r : ZMod S := u0 * ((l : ℕ) : ZMod S)⁻¹ with hr
  have hll : ((l : ℕ) : ZMod S) * ((l : ℕ) : ZMod S)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one l hlS
  have hxy : a * A / l ≤ b * A / l := by
    apply div_le_div_of_nonneg_right _ hl0.le
    nlinarith
  have h1 : ∀ w ∈ T, a * A / l ≤ (w : ℝ) ∧ (w : ℝ) ≤ b * A / l ∧ w ≡ r.val [MOD S] := by
    intro w hw
    rw [hT, Finset.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [hV, Finset.mem_filter, hU] at hu
    obtain ⟨⟨_, hu0, huI⟩, hlu⟩ := hu
    have hu_eq : l * (u / l) = u := Nat.mul_div_cancel' hlu
    have hmem := hI2 huI
    rw [Set.mem_Icc, le_div_iff₀ hA0, div_le_iff₀ hA0] at hmem
    have hcast : (u : ℝ) = l * ((u / l : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, hu_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ hl0]
      nlinarith
    · rw [le_div_iff₀ hl0]
      nlinarith
    · rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have hlw : ((l : ℕ) : ZMod S) * ((u / l : ℕ) : ZMod S) = u0 := by
        rw [← Nat.cast_mul, hu_eq, hu0]
      calc ((u / l : ℕ) : ZMod S)
          = (((l : ℕ) : ZMod S)⁻¹ * ((l : ℕ) : ZMod S)) * ((u / l : ℕ) : ZMod S) := by
            rw [mul_comm (((l : ℕ) : ZMod S)⁻¹), hll, one_mul]
        _ = r := by rw [mul_assoc, hlw, hr, mul_comm]
  have h2 : ∀ w : ℕ, a * A / l < (w : ℝ) → (w : ℝ) < b * A / l → w ≡ r.val [MOD S] →
      w ∈ T := by
    intro w hxw hwy hwv
    rw [div_lt_iff₀ hl0] at hxw
    rw [lt_div_iff₀ hl0] at hwy
    rw [hT, Finset.mem_image]
    refine ⟨l * w, ?_, Nat.mul_div_cancel_left w (by omega)⟩
    rw [hV, Finset.mem_filter, hU]
    refine ⟨⟨?_, ?_, ?_⟩, dvd_mul_right l w⟩
    · rw [Finset.mem_Icc]
      constructor
      · have hpos : (0 : ℝ) < ((l * w : ℕ) : ℝ) := by push_cast; nlinarith
        have := Nat.cast_pos.mp hpos
        omega
      · apply Nat.le_floor
        push_cast
        nlinarith
    · have hw' : (w : ZMod S) = r := by
        rw [← ZMod.natCast_zmod_val r]
        exact (ZMod.natCast_eq_natCast_iff w r.val S).mpr hwv
      push_cast
      rw [hw', hr, ← mul_assoc, mul_comm ((l : ℕ) : ZMod S) u0, mul_assoc, hll, mul_one]
    · apply hI1
      rw [Set.mem_Ioo, lt_div_iff₀ hA0, div_lt_iff₀ hA0]
      push_cast
      constructor <;> nlinarith
  have key := count_window S hS0 r.val (a * A / l) (b * A / l) (by positivity) hxy T h1 h2
  rw [hcardT] at key
  have e : (b * A / l - a * A / l) / S = A * (b - a) / (l * S) := by
    field_simp
  rw [e] at key
  exact key

/-- Node n19: `Rootcount.Nb`, with `C = 10`. -/
theorem nb_main : Nb := by
  refine ⟨10, ?_⟩
  intro A hA S hS u0 a b ha hab hb I hI1 hI2
  have hS0 : S ≠ 0 := hS.ne_zero
  have : NeZero S := ⟨hS0⟩
  have hA0 : 0 < A := by linarith
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS0
  have hS0' : (0 : ℝ) < S := by linarith
  obtain ⟨U, hPS, hU⟩ : ∃ U : Finset ℕ, progressionSum A S u0 I = ∑ u ∈ U, primeWeight u S ∧
      ∀ u, u ∈ U ↔ (u ∈ Finset.Icc 1 ⌊16 * A⌋₊ ∧ ((u : ZMod S) = u0 ∧ (u : ℝ) / A ∈ I)) := by
    unfold progressionSum
    classical
    exact ⟨_, rfl, fun u => Finset.mem_filter⟩
  set N := ⌊16 * A⌋₊ with hN
  have hUN : ∀ u ∈ U, 1 ≤ u ∧ u ≤ N := fun u hu => Finset.mem_Icc.mp ((hU u).mp hu).1
  rw [hPS, swap_sum S N U hUN]
  set L := A * (b - a) with hL
  have hL0 : 0 ≤ L := by rw [hL]; nlinarith
  have hL15 : L ≤ 15 * A := by rw [hL]; nlinarith
  set cS := ∑' l : ℕ, gS S l / l with hcS
  have hcS' : cS = 1 / (slFactor S * (Real.pi ^ 2 / 6)) := tsum_gS S
  have hsl := slFactor_pos S
  have hmain : A * (b - a) / ((S : ℝ) * (Real.pi ^ 2 / 6)) * (slFactor S)⁻¹ = L / S * cS := by
    rw [hcS', hL]
    field_simp
  rw [hmain]
  set n : ℕ → ℝ := fun l => ((U.filter (fun u => l ∣ u)).card : ℝ) with hn
  have hdecomp : ∑ l ∈ range (N + 1), gS S l * n l - L / S * cS =
      ∑ l ∈ range (N + 1), gS S l * (n l - L / (l * S)) +
        L / S * (∑ l ∈ range (N + 1), gS S l / l - cS) := by
    have e : ∑ l ∈ range (N + 1), gS S l * (L / (l * S)) =
        L / S * ∑ l ∈ range (N + 1), gS S l / l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [e]
    ring
  rw [hdecomp]
  -- the divisor-count error
  have hE1 : |∑ l ∈ range (N + 1), gS S l * (n l - L / (l * S))| ≤
      2 * ∑ l ∈ range (N + 1), (1 / (l : ℝ)) := by
    rw [Finset.mul_sum]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul]
    by_cases hl0 : l = 0
    · subst hl0
      simp [gS_zero]
    by_cases hc : Nat.Coprime l S
    · have hg := abs_gS_le S l
      have hcnt := count_l A hA S u0 a b ha hab hb I hI1 hI2 U hU l (by omega) hc
      calc |gS S l| * |n l - L / (l * S)| ≤ (1 / l) * 2 :=
            mul_le_mul hg hcnt (abs_nonneg _) (by positivity)
        _ = 2 * (1 / l) := by ring
    · have hg0 : gS S l = 0 := by simp only [gS, if_neg hc]
      rw [hg0, abs_zero, zero_mul]
      positivity
  -- the harmonic sum
  have hH : ∑ l ∈ range (N + 1), (1 / (l : ℝ)) ≤ 1 + Real.log N := by
    have h := harmonic_le_one_add_log N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    have e : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ range N, 1 / ((i + 1 : ℕ) : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    rw [← e]
    exact h
  -- the tail of the constant
  have hE2 : |L / S * (∑ l ∈ range (N + 1), gS S l / l - cS)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / S), abs_sub_comm]
    have ht := tail_gS_le S N
    have hN1 : 16 * A < (N : ℝ) + 1 := Nat.lt_floor_add_one (16 * A)
    have hLS : L / S ≤ 15 * A := by
      rw [div_le_iff₀ hS0']
      nlinarith
    calc L / S * |cS - ∑ l ∈ range (N + 1), gS S l / l| ≤ (15 * A) * (2 / ((N : ℝ) + 1)) :=
          mul_le_mul hLS ht (abs_nonneg _) (by positivity)
      _ ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  -- logarithms
  have hlogN : Real.log N ≤ 3 * Real.log 2 + Real.log (2 * A) := by
    have h32 : (32 : ℕ) ≤ N := Nat.le_floor (by push_cast; linarith)
    have hNpos : (0 : ℝ) < N := by
      have : (32 : ℝ) ≤ N := by exact_mod_cast h32
      linarith
    have h1 : Real.log N ≤ Real.log (16 * A) :=
      Real.log_le_log hNpos (Nat.floor_le (by positivity))
    have h2 : Real.log (16 * A) = Real.log 8 + Real.log (2 * A) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      ring_nf
    have h3 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog2A : 2 * Real.log 2 ≤ Real.log (2 * A) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * A)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hl2 := Real.log_two_gt_d9
  calc |∑ l ∈ range (N + 1), gS S l * (n l - L / (l * S)) +
        L / S * (∑ l ∈ range (N + 1), gS S l / l - cS)|
      ≤ |∑ l ∈ range (N + 1), gS S l * (n l - L / (l * S))| +
        |L / S * (∑ l ∈ range (N + 1), gS S l / l - cS)| := abs_add_le _ _
    _ ≤ 2 * (1 + Real.log N) + 2 := by linarith
    _ ≤ 10 * Real.log (2 * A) := by linarith

end Rootcount

end CopiedNb430Main

section CopiedOrderedAssemblyProof455

/-! unit : proof of n76 `((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → RootcountCPlan.FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Rootcount.Nb → Rootcount.SLCard → RootcountCPlan.OrderedC)`, the implication
(∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Nb → SLCard → OrderedC.
Witness: C0 = 300*CF + (1000/33)*|CN|, with CF from FiberEstimate and CN from Nb.
For D with A ≤ B, writing s = S, K = B(b2-a2)(b3-a3)/s², P = progressionSum A S (g0 0 0) I1,
Q = A(b1-a1)/(s·π²/6)·slFactor⁻¹:
 |#roots - K P| ≤ Σ_{u ∈ uRange} CF(B/u+1)u^0.99 s² ≤ 300 CF B A^0.99 s² (n73, n71, n74)
 |K P - K Q| ≤ K |CN| log 2A ≤ (1000/33)|CN| B A^0.99 (Nb, K ≤ 15B)
 mainTerm = K Q (SLCard)
 errorScale = B A^0.99 s² (min A B = A). -/

namespace RootcountCPlan
open scoped BigOperators

theorem oa_I1_sub (D : Data) : D.I1 ⊆ Set.Icc 1 16 := fun _ hx =>
  ⟨le_trans D.ha1 (D.hI1.2 hx).1, le_trans (D.hI1.2 hx).2 D.hb1⟩

theorem oa_I2_sub (D : Data) : D.I2 ⊆ Set.Icc 1 16 := fun _ hx =>
  ⟨le_trans D.ha2 (D.hI2.2 hx).1, le_trans (D.hI2.2 hx).2 D.hb2⟩

/-- Every u in uRange D has A ≤ u ≤ 16A, 1 ≤ u and the residue condition. -/
theorem oa_uRange_facts (D : Data) (u : ℕ) (hu : u ∈ uRange D) :
    D.A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16 * D.A ∧ 1 ≤ u ∧ (u : ZMod D.S) = D.g0 0 0 := by
  classical
  have hA : (0 : ℝ) < D.A := by linarith [D.hA]
  simp only [uRange, Finset.mem_filter, Finset.mem_Icc] at hu
  obtain ⟨⟨hu1, -⟩, hres, hI⟩ := hu
  have hmem := D.hI1.2 hI
  have hlo : 1 ≤ (u : ℝ) / D.A := le_trans D.ha1 hmem.1
  have hhi : (u : ℝ) / D.A ≤ 16 := le_trans hmem.2 D.hb1
  refine ⟨?_, ?_, hu1, hres⟩
  · rwa [le_div_iff₀ hA, one_mul] at hlo
  · rw [div_le_iff₀ hA] at hhi; linarith

/-- The sum of prime weights over uRange D is literally Nb's progression sum. -/
theorem oa_uRange_sum (D : Data) :
    ∑ u ∈ uRange D, Rootcount.primeWeight u D.S =
      Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1 := rfl

/-- log(2A) ≤ (200/99) A^(99/100) for A ≥ 2. -/
theorem oa_log_bound (A : ℝ) (hA : 2 ≤ A) :
    Real.log (2 * A) ≤ (200 / 99) * A ^ (99 / 100 : ℝ) := by
  have hA0 : 0 ≤ A := by linarith
  have h1 : Real.log (2 * A) ≤ (2 * A) ^ (99 / 100 : ℝ) / (99 / 100) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : (2 * A) ^ (99 / 100 : ℝ) = (2 : ℝ) ^ (99 / 100 : ℝ) * A ^ (99 / 100 : ℝ) :=
    Real.mul_rpow (by norm_num) hA0
  have h3 : (2 : ℝ) ^ (99 / 100 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ A ^ (99 / 100 : ℝ) := Real.rpow_nonneg hA0 _
  rw [h2] at h1
  calc Real.log (2 * A) ≤ (2 : ℝ) ^ (99 / 100 : ℝ) * A ^ (99 / 100 : ℝ) / (99 / 100) := h1
    _ ≤ 2 * A ^ (99 / 100 : ℝ) / (99 / 100) := by gcongr
    _ = (200 / 99) * A ^ (99 / 100 : ℝ) := by ring

/-- For A ≤ B the error scale is B A^(99/100) S². -/
theorem oa_errorScale_eq (D : Data) (h : D.A ≤ D.B) :
    errorScale D = D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 := by
  have hApos : 0 < D.A := by linarith [D.hA]
  have hpow : D.A ^ (99 / 100 : ℝ) = D.A * D.A ^ (-(1 / 100 : ℝ)) := by
    calc D.A ^ (99 / 100 : ℝ) = D.A ^ ((1 : ℝ) + (-(1 / 100 : ℝ))) := by norm_num
      _ = D.A ^ (1 : ℝ) * D.A ^ (-(1 / 100 : ℝ)) := Real.rpow_add hApos _ _
      _ = D.A * D.A ^ (-(1 / 100 : ℝ)) := by rw [Real.rpow_one]
  unfold errorScale
  rw [min_eq_left h, hpow]
  ring

/-- With SLCard, the main term factors as K * Q (no nonvanishing of slFactor needed). -/
theorem oa_mainTerm_eq (hSL : Rootcount.SLCard) (D : Data) :
    mainTerm D = D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
      (D.A * (D.b1 - D.a1) / ((D.S : ℝ) * (Real.pi ^ 2 / 6)) * (Rootcount.slFactor D.S)⁻¹) := by
  unfold mainTerm
  rw [hSL D.S D.hS]
  ring

theorem orderedAssembly_proof : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → RootcountCPlan.FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Rootcount.Nb → Rootcount.SLCard → RootcountCPlan.OrderedC) := by
  intro h70 h73 h71 h74 hNb hSL
  obtain ⟨CF, hCF0, hCF⟩ := h71
  obtain ⟨CN, hCN⟩ := hNb
  refine ⟨300 * CF + (1000 / 33) * |CN|, by positivity, ?_⟩
  intro D hAB
  have hApos : (0 : ℝ) < D.A := by linarith [D.hA]
  have hBpos : (0 : ℝ) < D.B := by linarith [D.hB]
  have hS1 : (1 : ℝ) ≤ (D.S : ℝ) := by
    have h : 1 ≤ D.S := Nat.one_le_iff_ne_zero.mpr D.hS.ne_zero
    exact_mod_cast h
  have hs2 : (1 : ℝ) ≤ (D.S : ℝ) ^ 2 := by nlinarith
  -- (a) finiteness, from n70
  refine ⟨h70 D.A D.B hApos hBpos D.S D.g0 D.I1 D.I2 D.I3 (oa_I1_sub D) (oa_I2_sub D), ?_⟩
  -- (b)-(d) fibre sum, from n73, n71, n74
  have hcount : (Nat.card (roots D) : ℝ) =
      ∑ u ∈ uRange D, (Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3) : ℝ) := by
    rw [h73 D, Nat.cast_sum]
  have hfib : ∀ u ∈ uRange D,
      |(Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3) : ℝ) -
        D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * Rootcount.primeWeight u D.S| ≤
      CF * (D.B / (u : ℝ) + 1) * (u : ℝ) ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 := by
    intro u hu
    obtain ⟨-, -, hu1, hres⟩ := oa_uRange_facts D u hu
    exact (hCF D.B D.hB u D.S hu1 D.hS D.g0 hres D.a2 D.b2 D.a3 D.b3 D.ha2 D.hab2 D.hb2
      D.ha3 D.hab3 D.hb3 D.I2 D.I3 D.hI2 D.hI3 D.hI3unit).2
  have hsum74 := h74 D.A D.B CF D.hA hAB hCF0 D.S (uRange D)
    (fun u hu => ⟨(oa_uRange_facts D u hu).1, (oa_uRange_facts D u hu).2.1⟩)
  have hstep1 : |(Nat.card (roots D) : ℝ) - D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
      Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1| ≤
      300 * CF * D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 := by
    rw [hcount, ← oa_uRange_sum D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ u ∈ uRange D, |(Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3) : ℝ) -
          D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * Rootcount.primeWeight u D.S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ uRange D, CF * (D.B / (u : ℝ) + 1) * (u : ℝ) ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 :=
          Finset.sum_le_sum hfib
      _ ≤ _ := hsum74
  -- (f) the progression sum, from Nb
  have hNbD := hCN D.A D.hA D.S D.hS (D.g0 0 0) D.a1 D.b1 D.ha1 D.hab1 D.hb1 D.I1 D.hI1.1 D.hI1.2
  -- (g) the main term, from SLCard; (h) the error scale
  rw [oa_mainTerm_eq hSL D, oa_errorScale_eq D hAB]
  -- bounds on K
  have hL2 : 0 ≤ D.b2 - D.a2 := by linarith [D.hab2]
  have hL2' : D.b2 - D.a2 ≤ 15 := by linarith [D.ha2, D.hb2]
  have hL3 : 0 ≤ D.b3 - D.a3 := by linarith [D.hab3]
  have hL3' : D.b3 - D.a3 ≤ 1 := by linarith [D.ha3, D.hb3]
  have hnum0 : 0 ≤ D.B * (D.b2 - D.a2) * (D.b3 - D.a3) :=
    mul_nonneg (mul_nonneg hBpos.le hL2) hL3
  have hK0 : 0 ≤ D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 :=
    div_nonneg hnum0 (by positivity)
  have hK15 : D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 ≤ 15 * D.B := by
    have hnum : D.B * (D.b2 - D.a2) * (D.b3 - D.a3) ≤ 15 * D.B := by
      have h23 : (D.b2 - D.a2) * (D.b3 - D.a3) ≤ 15 := by nlinarith
      nlinarith
    exact (div_le_self hnum0 hs2).trans hnum
  have hlog := oa_log_bound D.A D.hA
  have hlog0 : 0 ≤ Real.log (2 * D.A) := Real.log_nonneg (by linarith [D.hA])
  have hAp0 : 0 ≤ D.A ^ (99 / 100 : ℝ) := Real.rpow_nonneg hApos.le _
  have hPQ : |D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
        Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1 -
      D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
        (D.A * (D.b1 - D.a1) / ((D.S : ℝ) * (Real.pi ^ 2 / 6)) * (Rootcount.slFactor D.S)⁻¹)| ≤
      D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * (|CN| * Real.log (2 * D.A)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hK0]
    apply mul_le_mul_of_nonneg_left _ hK0
    exact hNbD.trans (mul_le_mul_of_nonneg_right (le_abs_self CN) hlog0)
  have hKlog : D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * (|CN| * Real.log (2 * D.A)) ≤
      (1000 / 33) * |CN| * (D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2) := by
    have hBA0 : 0 ≤ D.B * D.A ^ (99 / 100 : ℝ) := mul_nonneg hBpos.le hAp0
    calc D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * (|CN| * Real.log (2 * D.A))
        ≤ (15 * D.B) * (|CN| * ((200 / 99) * D.A ^ (99 / 100 : ℝ))) := by
          apply mul_le_mul hK15 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog (abs_nonneg CN)
      _ = (1000 / 33) * |CN| * (D.B * D.A ^ (99 / 100 : ℝ)) := by ring
      _ ≤ (1000 / 33) * |CN| * (D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_right hBA0 hs2
  calc _ ≤ |(Nat.card (roots D) : ℝ) - D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
          Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1| +
        |D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
          Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1 -
        D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
          (D.A * (D.b1 - D.a1) / ((D.S : ℝ) * (Real.pi ^ 2 / 6)) *
            (Rootcount.slFactor D.S)⁻¹)| := abs_sub_le _ _ _
    _ ≤ 300 * CF * D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 +
        (1000 / 33) * |CN| * (D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2) :=
        add_le_add hstep1 (hPQ.trans hKlog)
    _ = (300 * CF + (1000 / 33) * |CN|) * (D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2) := by
        ring

end RootcountCPlan

end CopiedOrderedAssemblyProof455

section CopiedRCAssembleOrderedC
namespace RootcountCAssembly
open RootcountCPlan
theorem ordered_of (h1 : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)) (h2 : (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3))) (h3 : FiberEstimate)
    (h4 : (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2)) (h5 : Rootcount.Nb) (h6 : Rootcount.SLCard)
    (h7 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → RootcountCPlan.FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Rootcount.Nb → Rootcount.SLCard → RootcountCPlan.OrderedC)) : OrderedC := h7 h1 h2 h3 h4 h5 h6
end RootcountCAssembly

end CopiedRCAssembleOrderedC

section CopiedFullAssemblyProof457

/-! Proof of the frozen implication `((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) → (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) → (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) → (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) → RootcountCPlan.OrderedC → Rootcount.C)` (node n81).
Witness: if `K` witnesses `OrderedC`, then `K + 150` witnesses `Rootcount.C`.
`(∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ)))` is not used: `swapTuple` is an involution on all of ℤ⁴. -/

namespace RootcountCPlan
open scoped BigOperators

theorem swapTuple_swapTuple457 (q : Quad) : swapTuple (swapTuple q) = q := by
  obtain ⟨u, c, v, d⟩ := q
  simp [swapTuple]

theorem swapTuple_injective457 : Function.Injective swapTuple := by
  intro x y h
  have h2 := congrArg swapTuple h
  rwa [swapTuple_swapTuple457, swapTuple_swapTuple457] at h2

theorem card_le_of_swap_image457 {X Y : Set Quad} (hY : Y.Finite)
    (h : swapTuple '' X ⊆ Y) : Nat.card X ≤ Nat.card Y := by
  rw [← Nat.card_image_of_injective swapTuple_injective457 X]
  exact Nat.card_mono hY h

/-- `errorScale D ≥ 1`: `m^(-1/100) ≥ m⁻¹` for `m = min A B ≥ 2`, and `A*B*S^2 ≥ m`. -/
theorem errorScale_ge_one457 (D : Data) : 1 ≤ errorScale D := by
  unfold errorScale
  have hA : 2 ≤ D.A := D.hA
  have hB : 2 ≤ D.B := D.hB
  have hS1 : (1 : ℝ) ≤ (D.S : ℝ) := by
    have h0 : D.S ≠ 0 := D.hS.ne_zero
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hm2 : 2 ≤ min D.A D.B := le_min hA hB
  have hm1 : (1 : ℝ) ≤ min D.A D.B := by linarith
  have hmpos : (0 : ℝ) < min D.A D.B := by linarith
  have hmB : min D.A D.B ≤ D.B := min_le_right _ _
  have hrp : (min D.A D.B) ^ (-1 : ℝ) ≤ (min D.A D.B) ^ (-(1/100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  rw [Real.rpow_neg_one] at hrp
  have hS2 : (1 : ℝ) ≤ (D.S : ℝ) ^ 2 := by nlinarith
  have hAB0 : 0 ≤ D.A * D.B := mul_nonneg (by linarith) (by linarith)
  have hX : min D.A D.B ≤ D.A * D.B * (D.S : ℝ) ^ 2 := by
    have h2 : D.B ≤ D.A * D.B := by nlinarith
    have h3 : D.A * D.B ≤ D.A * D.B * (D.S : ℝ) ^ 2 := by nlinarith
    linarith
  have hinv0 : 0 ≤ (min D.A D.B)⁻¹ := inv_nonneg.mpr hmpos.le
  have hcancel : min D.A D.B * (min D.A D.B)⁻¹ = 1 := mul_inv_cancel₀ hmpos.ne'
  have key : 1 ≤ D.A * D.B * (D.S : ℝ) ^ 2 * (min D.A D.B)⁻¹ := by
    have := mul_le_mul_of_nonneg_right hX hinv0
    linarith
  have hX0 : 0 ≤ D.A * D.B * (D.S : ℝ) ^ 2 := mul_nonneg hAB0 (sq_nonneg _)
  calc (1 : ℝ) ≤ D.A * D.B * (D.S : ℝ) ^ 2 * (min D.A D.B)⁻¹ := key
    _ ≤ D.A * D.B * (D.S : ℝ) ^ 2 * (min D.A D.B) ^ (-(1/100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hrp hX0

/-- The main-term denominator is either `0` (then every main term is `0`) or at least `3/2`. -/
theorem denom_cases457 (S : ℕ) : (Real.pi ^ 2 / 6 * (Nat.card (SL S) : ℝ)) = 0 ∨
    3/2 ≤ Real.pi ^ 2 / 6 * (Nat.card (SL S) : ℝ) := by
  rcases Nat.eq_zero_or_pos (Nat.card (SL S)) with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℝ) ≤ (Nat.card (SL S) : ℝ) := by exact_mod_cast h
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
    nlinarith

/-- Main-term shift when the third interval length moves by at most `δ = 1/(A*B)`. -/
theorem main_shift457 (A B L1 L2 l l' Q δ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hL1 : 0 ≤ L1) (hL1' : L1 ≤ 15) (hL2 : 0 ≤ L2) (hL2' : L2 ≤ 15)
    (hδ : δ = 1 / (A * B)) (hl : |l' - l| ≤ δ) (hQ : Q = 0 ∨ 3/2 ≤ Q) :
    |B * A * L2 * L1 * l' / Q - A * B * L1 * L2 * l / Q| ≤ 150 := by
  rcases hQ with hQ | hQ
  · simp [hQ]
  · have hQpos : 0 < Q := by linarith
    have hAB : 0 < A * B := mul_pos hA hB
    rw [show B * A * L2 * L1 * l' / Q - A * B * L1 * L2 * l / Q
        = (A * B) * (L1 * L2) * (l' - l) / Q by ring]
    rw [abs_div, abs_of_pos hQpos, div_le_iff₀ hQpos]
    rw [abs_mul, abs_mul, abs_of_pos hAB, abs_of_nonneg (mul_nonneg hL1 hL2)]
    have hL : L1 * L2 ≤ 225 := by nlinarith
    have h1 : (A * B) * |l' - l| ≤ 1 := by
      calc (A * B) * |l' - l| ≤ (A * B) * δ := mul_le_mul_of_nonneg_left hl hAB.le
        _ = 1 := by rw [hδ, mul_one_div_cancel hAB.ne']
    have h2 : 0 ≤ (A * B) * |l' - l| := mul_nonneg hAB.le (abs_nonneg _)
    calc A * B * (L1 * L2) * |l' - l| = (L1 * L2) * ((A * B) * |l' - l|) := by ring
      _ ≤ 225 * 1 := mul_le_mul hL h1 h2 (by norm_num)
      _ ≤ 150 * Q := by linarith

theorem fullAssembly_proof457 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) → (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) → (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) → (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) → RootcountCPlan.OrderedC → Rootcount.C) := by
  intro hFin _hComp hRes hInt hSand hOrd
  unfold OrderedC at hOrd
  obtain ⟨K, _hK, hOrdK⟩ := hOrd
  unfold Rootcount.C
  refine ⟨K + 150, ?_⟩
  intro A B hA hB S hS g0 a1 b1 a2 b2 a3 b3 ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
    I1 I2 I3 hI1l hI1u hI2l hI2u hI3l hI3u hI3unit
  let D : Data :=
    { A := A, B := B, hA := hA, hB := hB, S := S, hS := hS, g0 := g0,
      a1 := a1, b1 := b1, a2 := a2, b2 := b2, a3 := a3, b3 := b3,
      ha1 := ha1, hab1 := hab1, hb1 := hb1, ha2 := ha2, hab2 := hab2, hb2 := hb2,
      ha3 := ha3, hab3 := hab3, hb3 := hb3, I1 := I1, I2 := I2, I3 := I3,
      hI1 := ⟨hI1l, hI1u⟩, hI2 := ⟨hI2l, hI2u⟩, hI3 := ⟨hI3l, hI3u⟩,
      hI3unit := hI3unit }
  have hI1box : I1 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨le_trans ha1 (hI1u hx).1, le_trans (hI1u hx).2 hb1⟩
  have hI2box : I2 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨le_trans ha2 (hI2u hx).1, le_trans (hI2u hx).2 hb2⟩
  have hfinD : (RootSet A B S g0 I1 I2 I3).Finite :=
    hFin A B (by linarith) (by linarith) S g0 I1 I2 I3 hI1box hI2box
  refine ⟨hfinD, ?_⟩
  have hE1 : 1 ≤ errorScale D := errorScale_ge_one457 D
  have hEeq : errorScale D = A * B * (S : ℝ) ^ 2 * (min A B) ^ (-(1/100 : ℝ)) := rfl
  -- reduce the goal to a statement about `D`
  suffices hmain : |(Nat.card (roots D) : ℝ) - mainTerm D| ≤ (K + 150) * errorScale D by
    have h2 : (K + 150) * errorScale D =
        (K + 150) * A * B * (S : ℝ) ^ 2 * (min A B) ^ (-(1/100 : ℝ)) := by
      rw [hEeq]; ring
    rw [h2] at hmain
    exact hmain
  rcases le_or_gt A B with hAB | hBA
  · -- the ordered case A ≤ B
    obtain ⟨_, h⟩ := hOrdK D hAB
    have hE0 : 0 ≤ errorScale D := by linarith
    calc |(Nat.card (roots D) : ℝ) - mainTerm D| ≤ K * errorScale D := h
      _ ≤ (K + 150) * errorScale D := by linarith
  · -- the swapped case B < A (source line 1155)
    obtain ⟨e, he, _⟩ := hRes S
    have hsw : SwappedClass g0 (e g0) := he g0
    have hABpos : 0 < A * B := mul_pos (by linarith) (by linarith)
    have hδ0 : (0 : ℝ) ≤ 1 / (A * B) := le_of_lt (one_div_pos.mpr hABpos)
    have hJ : Interval a3 b3 I3 := ⟨ha3, hab3, hb3, hI3l, hI3u, hI3unit⟩
    obtain ⟨hIn, hOut, hLin, hLout⟩ := hInt a3 b3 (1 / (A * B)) hδ0 I3 hJ
    obtain ⟨hIn1, hIn2, hIn3, hIn4, hIn5, hIn6⟩ := hIn
    obtain ⟨hOut1, hOut2, hOut3, hOut4, hOut5, hOut6⟩ := hOut
    let Din : Data :=
      { A := B, B := A, hA := hB, hB := hA, S := S, hS := hS, g0 := e g0,
        a1 := a2, b1 := b2, a2 := a1, b2 := b1,
        a3 := innerLeft a3 b3 (1 / (A * B)), b3 := innerRight a3 b3 (1 / (A * B)),
        ha1 := ha2, hab1 := hab2, hb1 := hb2, ha2 := ha1, hab2 := hab1, hb2 := hb1,
        ha3 := hIn1, hab3 := hIn2, hb3 := hIn3,
        I1 := I2, I2 := I1, I3 := inner a3 b3 (1 / (A * B)),
        hI1 := ⟨hI2l, hI2u⟩, hI2 := ⟨hI1l, hI1u⟩,
        hI3 := ⟨hIn4, hIn5⟩, hI3unit := hIn6 }
    let Dout : Data :=
      { A := B, B := A, hA := hB, hB := hA, S := S, hS := hS, g0 := e g0,
        a1 := a2, b1 := b2, a2 := a1, b2 := b1,
        a3 := outerLeft a3 b3 (1 / (A * B)), b3 := outerRight a3 b3 (1 / (A * B)),
        ha1 := ha2, hab1 := hab2, hb1 := hb2, ha2 := ha1, hab2 := hab1, hb2 := hb1,
        ha3 := hOut1, hab3 := hOut2, hb3 := hOut3,
        I1 := I2, I2 := I1, I3 := outer a3 b3 (1 / (A * B)),
        hI1 := ⟨hI2l, hI2u⟩, hI2 := ⟨hI1l, hI1u⟩,
        hI3 := ⟨hOut4, hOut5⟩, hI3unit := hOut6 }
    have hBA' : Din.A ≤ Din.B := hBA.le
    have hBA'' : Dout.A ≤ Dout.B := hBA.le
    obtain ⟨_, hIn_est⟩ := hOrdK Din hBA'
    obtain ⟨hfinOut, hOut_est⟩ := hOrdK Dout hBA''
    obtain ⟨hs1, hs2⟩ := hSand D (e g0) hsw
    have hcard1 : Nat.card (roots Din) ≤ Nat.card (roots D) :=
      card_le_of_swap_image457 (X := roots Din) (Y := roots D) hfinD hs1
    have hcard2 : Nat.card (roots D) ≤ Nat.card (roots Dout) :=
      card_le_of_swap_image457 (X := roots D) (Y := roots Dout) hfinOut hs2
    have hEin : errorScale Din = errorScale D := by
      show B * A * (S : ℝ) ^ 2 * (min B A) ^ (-(1/100 : ℝ)) =
        A * B * (S : ℝ) ^ 2 * (min A B) ^ (-(1/100 : ℝ))
      rw [min_comm, mul_comm B A]
    have hEout : errorScale Dout = errorScale D := by
      show B * A * (S : ℝ) ^ 2 * (min B A) ^ (-(1/100 : ℝ)) =
        A * B * (S : ℝ) ^ 2 * (min A B) ^ (-(1/100 : ℝ))
      rw [min_comm, mul_comm B A]
    have hQ := denom_cases457 S
    have hshiftIn : |mainTerm Din - mainTerm D| ≤ 150 :=
      main_shift457 A B (b1 - a1) (b2 - a2) (b3 - a3)
        (innerRight a3 b3 (1 / (A * B)) - innerLeft a3 b3 (1 / (A * B))) _ (1 / (A * B))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rfl hLin hQ
    have hshiftOut : |mainTerm Dout - mainTerm D| ≤ 150 :=
      main_shift457 A B (b1 - a1) (b2 - a2) (b3 - a3)
        (outerRight a3 b3 (1 / (A * B)) - outerLeft a3 b3 (1 / (A * B))) _ (1 / (A * B))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rfl hLout hQ
    rw [hEin] at hIn_est
    rw [hEout] at hOut_est
    have c1 : (Nat.card (roots Din) : ℝ) ≤ (Nat.card (roots D) : ℝ) := by
      exact_mod_cast hcard1
    have c2 : (Nat.card (roots D) : ℝ) ≤ (Nat.card (roots Dout) : ℝ) := by
      exact_mod_cast hcard2
    rw [abs_le] at hIn_est hOut_est hshiftIn hshiftOut ⊢
    obtain ⟨i1, i2⟩ := hIn_est
    obtain ⟨o1, o2⟩ := hOut_est
    obtain ⟨s1, s2⟩ := hshiftIn
    obtain ⟨t1, t2⟩ := hshiftOut
    constructor
    · linarith
    · linarith

end RootcountCPlan

end CopiedFullAssemblyProof457

section CopiedRCAssembleC
namespace RootcountCAssembly
open RootcountCPlan
theorem root_of (h1 : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)) (h2 : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ)))) (h3 : (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e))
    (h4 : (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ)) (h5 : (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B))))) (h6 : OrderedC)
    (h7 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) → (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) → (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) → (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) → RootcountCPlan.OrderedC → Rootcount.C)) : Rootcount.C := h7 h1 h2 h3 h4 h5 h6
end RootcountCAssembly

end CopiedRCAssembleC


namespace RootcountCopies507

theorem source_n20 : Rootcount.SLCard :=
  RootcountSL.slCard

theorem source_n70 : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) :=
  RootcountCPlan.finiteRoots_proof

theorem source_n77 : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) :=
  RootcountCPlan.swapCompletionProof

theorem source_n78 : (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) :=
  RootcountCPlan.swapResidueProof

theorem source_n79 : (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) :=
  RootcountCPlan.swapIntervalFactsProof

theorem source_n80 : (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) :=
  RootcountSwap456.swapSandwich source_n77

theorem source_n73 : (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) :=
  RootcountCPlan.fiberDecomposition_proof source_n70

theorem source_n60 : RootcountCPlan.RuBridge :=
  RootcountCPlan.ruBridge_proof

theorem source_n61 : RootcountCPlan.CanonicalRu :=
  RootcountCPlan.canonicalRu_proof source_n60

theorem source_n18 : Rootcount.Na :=
  Rootcount.NaProof.na

theorem source_n49 : (∀ m : ℕ, _root_.tau3 m ≤ m.divisors.card^2) :=
  RootcountCPlan.tauCompare_proof

theorem source_n50 : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → m.divisors.card^k ≤ (k^k)^(2^k)*m) :=
  RootcountCPlan.ordinaryDivisorPower_proof

theorem source_n51 : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) :=
  RootcountCAssembly.tauPower_of source_n49 source_n50

theorem source_n15 : Rootcount.Orthogonality :=
  Rootcount.orthogonality_proof

theorem source_n16 : Rootcount.UnitInvariance :=
  Rootcount.unitInvariance_proof

theorem source_n17 : Rootcount.TmBound :=
  Rootcount.tmBound425

theorem source_n14 : Rootcount.K :=
  Rootcount.K_of_uses428 source_n15 source_n16 source_n17

theorem source_n53 : RootcountCPlan.TotientRatio :=
  RootcountCPlan.totientRatio_proof

theorem source_n66 : (Rootcount.K → RootcountCPlan.TotientRatio → RootcountCPlan.PointwiseK) :=
  RootcountJoins450.pointwiseFromK

theorem source_n64 : RootcountCPlan.PointwiseK :=
  RootcountCAssembly.pointwise_of source_n14 source_n53 source_n66

theorem source_n62 : RootcountCPlan.CRTReduction :=
  CRT440.main

theorem source_n63 : RootcountCPlan.GcdBounds :=
  RootcountCPlan.gcdBounds_proof

theorem source_n68 : (RootcountCPlan.PointwiseK → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.CRTReduction → RootcountCPlan.GcdBounds → RootcountCPlan.FullRuBounds) :=
  RootcountJoins450.allFromInputs

theorem source_n67 : RootcountCPlan.FullRuBounds :=
  RootcountCAssembly.fullRu_of source_n64 source_n51 source_n62 source_n63 source_n68

theorem source_n54 : RootcountCPlan.DFTBoxIdentity :=
  RootcountCPlan.dftBoxIdentity445

theorem source_n56 : RootcountCPlan.IntervalDFTBound :=
  RootcountCPlan.intervalDFTBound443

theorem source_n57 : RootcountCPlan.HarmonicGCD :=
  RootcountCPlan.harmonicGCD443

theorem source_n59 : (RootcountCPlan.DFTBoxIdentity → RootcountCPlan.IntervalDFTBound → RootcountCPlan.HarmonicGCD → RootcountCPlan.WeightedCyclicCounting) :=
  RootcountJoins450.weightedFromGeneric

theorem source_n58 : RootcountCPlan.WeightedCyclicCounting :=
  RootcountCAssembly.weighted_of source_n54 source_n56 source_n57 source_n59

theorem source_n69 : RootcountCPlan.LogAbsorption :=
  RootcountCPlan.logAbsorption_proof

theorem source_n72 : (RootcountCPlan.RuBridge → RootcountCPlan.CanonicalRu → Rootcount.Na → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.FullRuBounds → RootcountCPlan.WeightedCyclicCounting → RootcountCPlan.LogAbsorption → RootcountCPlan.FiberEstimate) :=
  RootcountFiber441.directFiberFromCounting

theorem source_n71 : RootcountCPlan.FiberEstimate :=
  RootcountCAssembly.fiber_of source_n60 source_n61 source_n18 source_n51 source_n67 source_n58 source_n69 source_n72

theorem source_n74 : (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) :=
  RootcountCPlan.sumFiberErrors_proof

theorem source_n19 : Rootcount.Nb :=
  Rootcount.nb_main

theorem source_n76 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → RootcountCPlan.FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Rootcount.Nb → Rootcount.SLCard → RootcountCPlan.OrderedC) :=
  RootcountCPlan.orderedAssembly_proof

theorem source_n75 : RootcountCPlan.OrderedC :=
  RootcountCAssembly.ordered_of source_n70 source_n73 source_n71 source_n74 source_n19 source_n20 source_n76

theorem source_n81 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) → (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) → (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) → (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) → RootcountCPlan.OrderedC → Rootcount.C) :=
  RootcountCPlan.fullAssembly_proof457

theorem source_n21 : Rootcount.C :=
  RootcountCAssembly.root_of source_n70 source_n77 source_n78 source_n79 source_n80 source_n75 source_n81

theorem target : Rootcount.C := source_n21

end RootcountCopies507

import RoughPlan

/-!
# UProdP931: `RoughPlan.UProd` (n39) from `RoughPlan.UPins` (n26)

Theorem `P931.uprod_of : RoughPlan.UPins → RoughPlan.UProd`, with `C = 2`.

* `u` is used only through the frozen statement `UPins` (values at `0`, `1`, prime powers, and
 multiplicativity on coprime arguments).
* Absolute summability: every partial sum of `|u|` is at most the Euler product of the local
 absolute sums `1 + |c_p|/(p-1)` (Mathlib's `EulerProduct.summable_and_hasSum_smoothNumbers_...`),
 which is at most `exp (K + 2)`, `K = ⌊Z⌋₊ + N + 2`.
* (i), (ii): Mathlib's `EulerProduct.eulerProduct`; the local sum is `1 + c_p/(p-1)`, i.e.
 `p/(p-1)` for `p ≤ Z` or `p ∣ N` and `1 - 1/(p-1)^2` otherwise; for `y ≥ ⌊Z⌋₊` the Euler product
 over `p ≤ y` is `cZ Z * P y`, and `cZ Z > 0`, so `P y → (∑ u)/cZ Z =: R`.
* (iii): for every `y`, `1 - 2/Z ≤ P y ≤ exp(s) ≤ 1 + 2 s`, `s = ∑_{p ∣ N, p > Z, p ≤ y} 1/(p-1)`,
 `s ≤ ω/(Z-1)`, `ω log Z ≤ log N`; the limit keeps the bound.
-/

open Finset Filter Topology

namespace P931

/-- The coefficient of `u` at prime powers: `u(p^e) = cf * p^{-e}` for `e ≥ 1`. -/
noncomputable def cf (Z : ℝ) (N p : ℕ) : ℝ :=
  if (p : ℝ) ≤ Z ∨ p ∣ N then 1 else -1 / ((p : ℝ) - 1)

/-- The partial product of the frozen statement `UProd` (i). -/
noncomputable def Pp (Z : ℝ) (N y : ℕ) : ℝ :=
  ∏ p ∈ (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)),
    (if p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2)

lemma cf_abs_le_one (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) : |cf Z N p| ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold cf
  split_ifs
  · simp
  · rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    exact div_le_one_of_le₀ (by linarith) (by linarith)

lemma u_pow (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    RoughPlan.u Z N (p ^ e) = if e = 0 then 1 else cf Z N p * ((p : ℝ) ^ e)⁻¹ := by
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    simp [(hU.1 Z N).2]
  · rw [if_neg (by omega), hU.2.1 Z N p e hp he]
    unfold cf
    split_ifs <;> ring

lemma norm_u_pow (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ‖RoughPlan.u Z N (p ^ e)‖ = if e = 0 then 1 else |cf Z N p| * ((p : ℝ) ^ e)⁻¹ := by
  rw [u_pow hU Z N hp e, Real.norm_eq_abs]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs
  · simp
  · rw [abs_mul, abs_inv, abs_of_pos (pow_pos hp0 e)]

/-- The local geometric series `1 + ∑_{e ≥ 1} c p^{-e} = 1 + c/(p-1)`. -/
lemma geom_local (c : ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => if e = 0 then (1 : ℝ) else c * ((p : ℝ) ^ e)⁻¹)
      (1 + c / ((p : ℝ) - 1)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left c
  have hi := hasSum_ite_eq (0 : ℕ) (1 - c)
  have hs := hg.add hi
  convert hs using 1
  · funext e
    by_cases he : e = 0
    · subst he
      simp
    · simp [he, inv_pow]
  · have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hq : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp
    rw [hq]
    field_simp
    ring

lemma hasSum_local (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => RoughPlan.u Z N (p ^ e)) (1 + cf Z N p / ((p : ℝ) - 1)) := by
  have := geom_local (cf Z N p) hp
  convert this using 1
  funext e
  exact u_pow hU Z N hp e

lemma hasSum_norm_local (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => ‖RoughPlan.u Z N (p ^ e)‖) (1 + |cf Z N p| / ((p : ℝ) - 1)) := by
  have := geom_local (|cf Z N p|) hp
  convert this using 1
  funext e
  exact norm_u_pow hU Z N hp e

/-- Every truncation of a nonnegative multiplicative series is at most the Euler product over the
primes below the truncation point. -/
lemma sum_range_le_euler {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfz : f 0 = 0) (hf1 : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖f (p ^ e)‖)) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ ∏ p ∈ n.primesBelow, ∑' e : ℕ, f (p ^ e) := by
  have hH := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hmul hsum n).2
  have hH2 := (hasSum_subtype_iff_indicator (f := f) (s := (n.smoothNumbers : Set ℕ))).mp hH
  calc ∑ i ∈ range n, f i = ∑ i ∈ range n, Set.indicator (n.smoothNumbers) f i := by
        refine sum_congr rfl fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with h0 | hpos
        · subst h0
          simp [Set.indicator_apply, hfz]
        · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hpos (mem_range.mp hi))]
    _ ≤ ∏ p ∈ n.primesBelow, ∑' e : ℕ, f (p ^ e) :=
        sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun j _ => hf0 j) i) hH2

/-- `∏ (1 + a_i) ≤ exp (∑ a_i)` for `a_i ≥ 0`. -/
lemma prod_one_add_le_exp (S : Finset ℕ) (a : ℕ → ℝ) (h : ∀ i ∈ S, 0 ≤ a i) :
    ∏ i ∈ S, (1 + a i) ≤ Real.exp (∑ i ∈ S, a i) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun i hi => by linarith [h i hi]) (fun i _ => ?_)
  linarith [Real.add_one_le_exp (a i)]

/-- Weierstrass: `1 - ∑ c_i ≤ ∏ (1 - c_i)` for `0 ≤ c_i ≤ 1`. -/
lemma one_sub_sum_le_prod (S : Finset ℕ) (c : ℕ → ℝ) (h0 : ∀ i ∈ S, 0 ≤ c i)
    (h1 : ∀ i ∈ S, c i ≤ 1) : 1 - ∑ i ∈ S, c i ≤ ∏ i ∈ S, (1 - c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hca0 := h0 a (mem_insert_self a S)
    have hca1 := h1 a (mem_insert_self a S)
    have hsum0 : 0 ≤ ∑ i ∈ S, c i := sum_nonneg (fun i hi => h0 i (mem_insert_of_mem hi))
    have hm : (1 - c a) * (1 - ∑ i ∈ S, c i) ≤ (1 - c a) * ∏ i ∈ S, (1 - c i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

/-- `exp s ≤ 1 + 2 s` for `0 ≤ s ≤ 1`. -/
lemma exp_le_one_add_two_mul {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Real.exp s ≤ 1 + 2 * s := by
  have h := Real.exp_bound (x := s) (by rw [abs_of_nonneg h0]; exact h1) (n := 1) one_pos
  have h' : |Real.exp s - 1| ≤ s * 2 := by
    simpa [abs_of_nonneg h0] using h
  have := (abs_le.mp h').2
  linarith

/-- Telescoping tail: `∑_{k ∈ S} 1/(k-1)^2 ≤ 1/(m-1)` when every `k ∈ S` exceeds `m ≥ 2`. -/
lemma tail_sq {m : ℕ} (hm : 2 ≤ m) (S : Finset ℕ) (hS : ∀ k ∈ S, m < k) :
    ∑ k ∈ S, 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((m : ℝ) - 1) := by
  have key : ∀ y : ℕ, m ≤ y →
      ∑ k ∈ Ioc m y, 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / ((y : ℝ) - 1) := by
    intro y hy
    induction y, hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [sum_Ioc_succ_top hy]
      have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast le_trans hm hy
      have hy1 : (0 : ℝ) < (y : ℝ) - 1 := by linarith
      have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
      have hc : ((y + 1 : ℕ) : ℝ) - 1 = (y : ℝ) := by push_cast; ring
      rw [hc]
      have e1 : 1 / ((y : ℝ) - 1) - 1 / (y : ℝ) = 1 / (((y : ℝ) - 1) * y) := by
        field_simp
        ring
      have e2 : 1 / (y : ℝ) ^ 2 ≤ 1 / (((y : ℝ) - 1) * y) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
  set y := max m (S.sup id) with hydef
  have hsub : S ⊆ Ioc m y := by
    intro k hk
    rw [mem_Ioc]
    refine ⟨hS k hk, ?_⟩
    have : k ≤ S.sup id := le_sup (f := id) hk
    omega
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast le_trans hm (le_max_left _ _)
  have hlast : 0 ≤ 1 / ((y : ℝ) - 1) := by
    apply div_nonneg zero_le_one
    linarith
  calc ∑ k ∈ S, 1 / ((k : ℝ) - 1) ^ 2 ≤ ∑ k ∈ Ioc m y, 1 / ((k : ℝ) - 1) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / ((m : ℝ) - 1) - 1 / ((y : ℝ) - 1) := key y (le_max_left _ _)
    _ ≤ 1 / ((m : ℝ) - 1) := by linarith

/-- Absolute summability of `u Z N` for `N ≥ 1` (any real `Z`). -/
lemma summable_norm_u (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun v : ℕ => ‖RoughPlan.u Z N v‖) := by
  set K : ℕ := ⌊Z⌋₊ + N + 2 with hKdef
  refine summable_of_sum_range_le (c := Real.exp ((K : ℝ) + 2)) (fun n => norm_nonneg _)
    (fun n => ?_)
  set f : ℕ → ℝ := fun v => ‖RoughPlan.u Z N v‖ with hfdef
  have hf0 : ∀ n, 0 ≤ f n := fun n => norm_nonneg _
  have hfz : f 0 = 0 := by simp [f, (hU.1 Z N).1]
  have hf1 : f 1 = 1 := by simp [f, (hU.1 Z N).2]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [f]
    rw [hU.2.2.1 Z N m n h, norm_mul]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖f (p ^ e)‖) := by
    intro p hp
    simp only [f, norm_norm]
    exact (hasSum_norm_local hU Z N hp).summable
  have hterm : ∀ p ∈ n.primesBelow, |cf Z N p| / ((p : ℝ) - 1) ≤
      if p ≤ K then 1 else 1 / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesBelow hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    split_ifs with hpK
    · exact div_le_one_of_le₀ (by linarith [cf_abs_le_one Z N hpp]) hp1.le
    · have hZp : Z < (p : ℝ) := by
        have h3 := Nat.lt_floor_add_one Z
        have h4 : ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌊Z⌋₊ + 1 ≤ p)
        push_cast at h4
        linarith
      have hnd : ¬ p ∣ N := by
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hcf : cf Z N p = -1 / ((p : ℝ) - 1) := by
        unfold cf
        rw [if_neg]
        push_neg
        exact ⟨hZp, hnd⟩
      rw [hcf, abs_div, abs_neg, abs_one, abs_of_pos hp1, div_div, ← pow_two]
  have hsumle : ∑ p ∈ n.primesBelow, |cf Z N p| / ((p : ℝ) - 1) ≤ (K : ℝ) + 2 := by
    calc ∑ p ∈ n.primesBelow, |cf Z N p| / ((p : ℝ) - 1)
        ≤ ∑ p ∈ n.primesBelow, (if p ≤ K then (1 : ℝ) else 1 / ((p : ℝ) - 1) ^ 2) :=
          sum_le_sum hterm
      _ = ∑ p ∈ n.primesBelow.filter (fun p => p ≤ K), (1 : ℝ) +
            ∑ p ∈ n.primesBelow.filter (fun p => ¬ p ≤ K), 1 / ((p : ℝ) - 1) ^ 2 := sum_ite _ _
      _ ≤ ((K : ℝ) + 1) + 1 := by
          apply add_le_add
          · rw [sum_const, nsmul_eq_mul, mul_one]
            have hsub : n.primesBelow.filter (fun p => p ≤ K) ⊆ range (K + 1) := by
              intro p hp
              rw [mem_filter] at hp
              rw [mem_range]
              omega
            have := card_le_card hsub
            rw [card_range] at this
            exact_mod_cast this
          · have hK2 : 2 ≤ K := by omega
            have ht := tail_sq hK2 (n.primesBelow.filter (fun p => ¬ p ≤ K)) (by
              intro k hk
              rw [mem_filter] at hk
              omega)
            have hK1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
              have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 3 ≤ K)
              linarith
            have : 1 / ((K : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hK1 (by linarith)
            linarith
      _ = (K : ℝ) + 2 := by ring
  calc ∑ i ∈ range n, ‖RoughPlan.u Z N i‖ = ∑ i ∈ range n, f i := rfl
    _ ≤ ∏ p ∈ n.primesBelow, ∑' e : ℕ, f (p ^ e) := sum_range_le_euler hf0 hfz hf1 hmul hsum n
    _ = ∏ p ∈ n.primesBelow, (1 + |cf Z N p| / ((p : ℝ) - 1)) := by
        refine prod_congr rfl fun p hp => ?_
        exact (hasSum_norm_local hU Z N (Nat.prime_of_mem_primesBelow hp)).tsum_eq
    _ ≤ Real.exp (∑ p ∈ n.primesBelow, |cf Z N p| / ((p : ℝ) - 1)) := by
        apply prod_one_add_le_exp
        intro p hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
        exact div_nonneg (abs_nonneg _) (by linarith)
    _ ≤ Real.exp ((K : ℝ) + 2) := Real.exp_le_exp.mpr hsumle

lemma cZ_pos (Z : ℝ) : 0 < Rough.cZ Z := by
  unfold Rough.cZ
  apply prod_pos
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  apply div_pos <;> linarith

/-- For `y ≥ ⌊Z⌋₊`, the Euler product over the primes `p ≤ y` is `cZ Z * Pp Z N y`. -/
lemma euler_eq (Z : ℝ) (N : ℕ) (y : ℕ) (hy : ⌊Z⌋₊ ≤ y) :
    ∏ p ∈ (y + 1).primesBelow, (1 + cf Z N p / ((p : ℝ) - 1)) = Rough.cZ Z * Pp Z N y := by
  rw [← prod_filter_mul_prod_filter_not ((y + 1).primesBelow) (fun p : ℕ => (p : ℝ) ≤ Z)]
  have hA : ((y + 1).primesBelow.filter (fun p : ℕ => (p : ℝ) ≤ Z)) =
      (Icc 1 ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, mem_Icc]
    constructor
    · rintro ⟨⟨_, hp⟩, hpZ⟩
      exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff' hp.ne_zero).mpr hpZ⟩, hp⟩
    · rintro ⟨⟨_, hpZ⟩, hp⟩
      exact ⟨⟨by omega, hp⟩, (Nat.le_floor_iff' hp.ne_zero).mp hpZ⟩
  have hB : ((y + 1).primesBelow.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z)) =
      (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)) := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, mem_Icc, not_le]
    constructor
    · rintro ⟨⟨hpy, hp⟩, hpZ⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp, hpZ⟩
    · rintro ⟨⟨_, hpy⟩, hp, hpZ⟩
      exact ⟨⟨by omega, hp⟩, hpZ⟩
  rw [hA, hB]
  unfold Rough.cZ Pp
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have hp' := mem_filter.mp hp
    have hpZ : (p : ℝ) ≤ Z := (Nat.le_floor_iff' hp'.2.ne_zero).mp (mem_Icc.mp hp'.1).2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.2.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hcf : cf Z N p = 1 := by
      unfold cf
      rw [if_pos (Or.inl hpZ)]
    rw [hcf]
    field_simp
    ring
  · refine prod_congr rfl fun p hp => ?_
    have hp' := mem_filter.mp hp
    have hpZ : Z < (p : ℝ) := hp'.2.2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.2.1.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold cf
    by_cases hd : p ∣ N
    · rw [if_pos (Or.inr hd), if_pos hd]
      field_simp
      ring
    · rw [if_neg (by push_neg; exact ⟨hpZ, hd⟩), if_neg hd]
      field_simp
      ring

/-- Clause (iii) for every partial product: `|Pp Z N y - 1| ≤ 2 (1 + log N)/Z`. -/
lemma Pp_bound (Z : ℝ) (N : ℕ) (hN : 1 ≤ N) (hZ : Real.exp 2 ≤ Z) (hNZ : Real.log N ≤ Z)
    (y : ℕ) : |Pp Z N y - 1| ≤ 2 * (1 + Real.log N) / Z := by
  have he1 := Real.exp_one_gt_d9
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hZ7 : (7 : ℝ) ≤ Z := by
    have : (7 : ℝ) ≤ Real.exp 2 := by
      rw [he2]
      nlinarith
    linarith
  have hZpos : 0 < Z := by linarith
  have hlogZ : 2 ≤ Real.log Z := (Real.le_log_iff_exp_le hZpos).mpr hZ
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set S := (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)) with hSdef
  have hS : ∀ p ∈ S, p.Prime ∧ Z < (p : ℝ) := fun p hp => (mem_filter.mp hp).2
  have hS2 : ∀ p ∈ S, (2 : ℝ) ≤ (p : ℝ) := fun p hp => by exact_mod_cast (hS p hp).1.two_le
  -- the two comparison sequences
  set b : ℕ → ℝ := fun p => if p ∣ N then 1 / ((p : ℝ) - 1) else 0 with hbdef
  set c : ℕ → ℝ := fun p => if p ∣ N then 0 else 1 / ((p : ℝ) - 1) ^ 2 with hcdef
  have hc1 : ∀ p ∈ S, c p ≤ 1 := by
    intro p hp
    have h2 := hS2 p hp
    simp only [c]
    split_ifs
    · exact zero_le_one
    · apply div_le_one_of_le₀ _ (by positivity)
      nlinarith
  have hc0 : ∀ p ∈ S, 0 ≤ c p := by
    intro p hp
    simp only [c]
    split_ifs
    · exact le_refl 0
    · positivity
  have hb0 : ∀ p ∈ S, 0 ≤ b p := by
    intro p hp
    have h2 := hS2 p hp
    simp only [b]
    split_ifs
    · exact div_nonneg zero_le_one (by linarith)
    · exact le_refl 0
  have hG0 : ∀ p ∈ S, 0 ≤ (if p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have h2 := hS2 p hp
    have := hc1 p hp
    simp only [c] at this
    split_ifs with hd
    · exact div_nonneg (by linarith) (by linarith)
    · rw [if_neg hd] at this
      linarith
  have hup : Pp Z N y ≤ Real.exp (∑ p ∈ S, b p) := by
    calc Pp Z N y ≤ ∏ p ∈ S, (1 + b p) := by
          refine prod_le_prod₀ hG0 (fun p hp => ?_)
          have h2 := hS2 p hp
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          simp only [b]
          split_ifs
          · field_simp
            ring_nf
            rfl
          · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
            linarith
      _ ≤ Real.exp (∑ p ∈ S, b p) := prod_one_add_le_exp S b hb0
  have hlow : 1 - ∑ p ∈ S, c p ≤ Pp Z N y := by
    calc 1 - ∑ p ∈ S, c p ≤ ∏ p ∈ S, (1 - c p) := one_sub_sum_le_prod S c hc0 hc1
      _ ≤ Pp Z N y := by
          refine prod_le_prod₀ (fun p hp => by linarith [hc1 p hp]) (fun p hp => ?_)
          have h2 := hS2 p hp
          simp only [c]
          split_ifs
          · rw [sub_zero]
            rw [one_le_div (by linarith)]
            linarith
          · exact le_refl _
  -- the primes above `Z` dividing `N`
  set T := S.filter (fun p => p ∣ N) with hTdef
  have hsumb : ∑ p ∈ S, b p = ∑ p ∈ T, 1 / ((p : ℝ) - 1) :=
    (Finset.sum_filter (s := S) (fun p => p ∣ N) (fun p => 1 / ((p : ℝ) - 1))).symm
  have hTdvd : ∏ p ∈ T, p ∣ N := by
    have hsub : T ⊆ N.primeFactors := by
      intro p hp
      have hp' := mem_filter.mp hp
      rw [Nat.mem_primeFactors]
      exact ⟨(hS p hp'.1).1, hp'.2, by omega⟩
    exact (prod_dvd_prod_of_subset T N.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd N)
  have hTle : (∏ p ∈ T, (p : ℝ)) ≤ (N : ℝ) := by
    have h1 := Nat.le_of_dvd (by omega) hTdvd
    have h2 : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_prod] at h2
  have hZT : Z ^ T.card ≤ ∏ p ∈ T, (p : ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hZpos.le) (fun p hp => (hS p (mem_filter.mp hp).1).2.le)
  have hlog : (T.card : ℝ) * Real.log Z ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hZpos _) (hZT.trans hTle)
  have hcard : (T.card : ℝ) ≤ Real.log N / 2 := by
    have h0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hsb : ∑ p ∈ S, b p ≤ Real.log N / (2 * (Z - 1)) := by
    rw [hsumb]
    calc ∑ p ∈ T, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ T, 1 / (Z - 1) := by
          refine sum_le_sum fun p hp => ?_
          have hpZ := (hS p (mem_filter.mp hp).1).2
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
      _ = (T.card : ℝ) * (1 / (Z - 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Real.log N / 2) * (1 / (Z - 1)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg zero_le_one (by linarith))
      _ = Real.log N / (2 * (Z - 1)) := by
          field_simp
  have hsb0 : 0 ≤ ∑ p ∈ S, b p := sum_nonneg hb0
  have hsb1 : ∑ p ∈ S, b p ≤ 1 := by
    have : Real.log N / (2 * (Z - 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hexp := exp_le_one_add_two_mul hsb0 hsb1
  -- the tail of the ordinary primes
  have hfl2 : 2 ≤ ⌊Z⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsc : ∑ p ∈ S, c p ≤ 2 / Z := by
    calc ∑ p ∈ S, c p ≤ ∑ p ∈ S, 1 / ((p : ℝ) - 1) ^ 2 := by
          refine sum_le_sum fun p hp => ?_
          simp only [c]
          split_ifs
          · positivity
          · exact le_refl _
      _ ≤ 1 / ((⌊Z⌋₊ : ℝ) - 1) := by
          apply tail_sq hfl2 S
          intro k hk
          have hkZ := (hS k hk).2
          have hfl : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le hZpos.le
          exact_mod_cast (lt_of_le_of_lt hfl hkZ)
      _ ≤ 2 / Z := by
          have hfl := Nat.lt_floor_add_one Z
          rw [div_le_div_iff₀ (by linarith) hZpos]
          linarith
  rw [abs_le]
  constructor
  · have : 2 / Z ≤ 2 * (1 + Real.log N) / Z := by
      apply div_le_div_of_nonneg_right _ hZpos.le
      linarith
    linarith
  · have : 2 * (Real.log N / (2 * (Z - 1))) ≤ 2 * (1 + Real.log N) / Z := by
      have hZ1 : 0 < Z - 1 := by linarith
      rw [show 2 * (Real.log N / (2 * (Z - 1))) = Real.log N / (Z - 1) by field_simp]
      rw [div_le_div_iff₀ hZ1 hZpos]
      nlinarith
    linarith

/-- `RoughPlan.UProd` from `RoughPlan.UPins`, with `C = 2`. -/
theorem uprod_of (hU : RoughPlan.UPins) : RoughPlan.UProd := by
  refine ⟨2, fun Z N hN => ?_⟩
  have hsn := summable_norm_u hU Z N hN
  have hs : Summable (fun v => RoughPlan.u Z N v) := hsn.of_norm
  have hcZ := cZ_pos Z
  have hE := EulerProduct.eulerProduct (f := fun v => RoughPlan.u Z N v) (hU.1 Z N).2
    (fun {m n} h => hU.2.2.1 Z N m n h) hsn (hU.1 Z N).1
  have hE1 := hE.comp (tendsto_add_atTop_nat 1)
  have hT : Tendsto (fun y : ℕ => Rough.cZ Z * Pp Z N y) atTop
      (𝓝 (∑' v, RoughPlan.u Z N v)) := by
    refine hE1.congr' ?_
    filter_upwards [eventually_ge_atTop ⌊Z⌋₊] with y hy
    simp only [Function.comp]
    rw [← euler_eq Z N y hy]
    refine prod_congr rfl fun p hp => ?_
    exact (hasSum_local hU Z N (Nat.prime_of_mem_primesBelow hp)).tsum_eq
  have hP : Tendsto (fun y : ℕ => Pp Z N y) atTop
      (𝓝 ((∑' v, RoughPlan.u Z N v) / Rough.cZ Z)) := by
    have := hT.div_const (Rough.cZ Z)
    simpa [mul_div_cancel_left₀ _ hcZ.ne'] using this
  refine ⟨(∑' v, RoughPlan.u Z N v) / Rough.cZ Z, hP, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hcZ.ne']
    exact hs.hasSum
  · intro hZ hNZ
    exact le_of_tendsto' ((hP.sub_const 1).abs) (fun y => Pp_bound Z N hN hZ hNZ y)

end P931

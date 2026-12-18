import RoughPlan

/-!
# UMassP926: proof of `RoughPlan.UMass` (n29) from `RoughPlan.UPins` (n26) and
`RoughPlan.PrimeBounds` (n28)

Gate form: `pg lean n29 --file UMassP926.lean --module UMassP926 --decl P926.umass_of --uses n26 --uses n28`.
Fresh namespace `P926`; no definition of the frozen files is restated.

Plan, for `Z ≥ e^2`, `1 ≤ N`, `log N ≤ Z`, `0 ≤ s`, `s log Z ≤ 1` (so `s ≤ 1/2`), `q_p = p^{s-1}`:
* (A) `umass_euler` (from `UPins`): `∑_{1 ≤ v ≤ V} |u v| v^s ≤ ∏_{p < V+1} (1 + c_p q_p/(1 - q_p))`, with
 `c_p = 1` if `p ≤ Z` or `p ∣ N` and `c_p = 1/(p-1)` otherwise (Euler product of the finite sum).
* (B) `small_primes` (from `PrimeBounds` (a), (c)): `∏_{p ≤ Z} (1 + q_p/(1 - q_p)) ≤ K log Z`.
* (C) `omega_two_le`: the number `ω` of primes `p ∣ N` with `p > Z` satisfies `2 ω ≤ Z`
 (`Z^ω ≤ ∏ p ≤ N`, so `ω log Z ≤ log N ≤ Z`, and `log Z ≥ 2`).
* (D) `big_primes`: for `p > Z`, `q_p ≤ Z^{s-1} ≤ e/Z ≤ 1/2`, so the factor at `p ∣ N` is at most
 `1 + 2e/Z`, and the factor at `p ∤ N` is at most `1 + 4 p^{-3/2}` (`q_p ≤ p^{-1/2}`); the product over
 `p > Z` is at most `exp(e + 4 ∑' n^{-3/2})`.
* (E) `euler_le`: (A) with the product split at `Z`, (B) and (D): `∑_{v ≤ V} |u v| v^s ≤ K' log Z`.
* `umass_of`: (E) at `s = σ = 1/(2 log Z)`, and at `s = 2σ = 1/log Z` with `log v ≤ v^σ/σ`.
-/

open Finset

namespace P926

/-! ## (A) The finite sum against the Euler product (from `UPins`) -/

/-- Every truncation of a nonnegative multiplicative series is at most the Euler product over the
primes below `V + 1`. -/
theorem trunc_le_euler {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => f (p ^ n))) (V : ℕ) :
    ∑ v ∈ Icc 1 V, f v ≤ ∏ p ∈ (V + 1).primesBelow, ∑' n : ℕ, f (p ^ n) := by
  have hsum' : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖f (p ^ n)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hsum hp
  have hH := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf₁ hmul hsum' (V + 1)).2
  have hH2 := (hasSum_subtype_iff_indicator (f := f)
    (s := ((V + 1).smoothNumbers : Set ℕ))).mp hH
  calc ∑ v ∈ Icc 1 V, f v = ∑ v ∈ Icc 1 V, Set.indicator ((V + 1).smoothNumbers) f v := by
        refine sum_congr rfl fun v hv => ?_
        rw [mem_Icc] at hv
        rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (by omega) (by omega))]
    _ ≤ ∏ p ∈ (V + 1).primesBelow, ∑' n : ℕ, f (p ^ n) :=
        sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun j _ => hf0 j) i) hH2

/-- The local weight `c_p`: `1` at a good prime (`p ≤ Z` or `p ∣ N`), `1/(p-1)` otherwise. -/
noncomputable def cw (Z : ℝ) (N p : ℕ) : ℝ :=
  if (p : ℝ) ≤ Z ∨ p ∣ N then 1 else 1 / ((p : ℝ) - 1)

lemma cw_nonneg (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ cw Z N p := by
  unfold cw
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs
  · exact zero_le_one
  · exact div_nonneg zero_le_one (by linarith)

/-- `|u(p^j)| = c_p p^{-j}` for `j ≥ 1` (from `UPins`). -/
lemma abs_u_prime_pow (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : 1 ≤ j) :
    |RoughPlan.u Z N (p ^ j)| = cw Z N p * ((p : ℝ) ^ j)⁻¹ := by
  rw [hU.2.1 Z N p j hp hj]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpj : 0 < ((p : ℝ) ^ j)⁻¹ := inv_pos.mpr (pow_pos (by linarith) j)
  unfold cw
  split_ifs with h
  · rw [one_mul, abs_of_pos hpj]
  · have hp1 : 0 < (p : ℝ) - 1 := by linarith
    rw [abs_div, abs_neg, abs_of_pos hpj, abs_of_pos hp1]
    field_simp

/-- `(p^e)^s = (p^s)^e` for the natural power `p^e` cast to `ℝ`. -/
lemma cast_pow_rpow {p : ℕ} (e : ℕ) (s : ℝ) :
    (((p ^ e : ℕ) : ℝ)) ^ s = ((p : ℝ) ^ s) ^ e := by
  have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0,
    ← Real.rpow_mul h0, mul_comm]

/-- The summand at `p^(e+1)`: `|u(p^{e+1})| p^{(e+1)s} = c_p q q^e`, `q = p^{s-1}`. -/
lemma term_succ (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) (s : ℝ)
    (e : ℕ) :
    |RoughPlan.u Z N (p ^ (e + 1))| * (((p ^ (e + 1) : ℕ) : ℝ)) ^ s =
      cw Z N p * (p : ℝ) ^ (s - 1) * ((p : ℝ) ^ (s - 1)) ^ e := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [abs_u_prime_pow hU Z N hp (Nat.succ_pos e), cast_pow_rpow, Real.rpow_sub_one hp0,
    div_pow, pow_succ, pow_succ]
  have hps : 0 < (p : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  field_simp

/-- The local series: `∑_e |u(p^e)| p^{e s} = 1 + c_p q/(1-q)`, `q = p^{s-1} < 1`. -/
theorem local_hasSum (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs1 : s < 1) :
    HasSum (fun e : ℕ => |RoughPlan.u Z N (p ^ e)| * (((p ^ e : ℕ) : ℝ)) ^ s)
      (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq0 : 0 ≤ (p : ℝ) ^ (s - 1) := Real.rpow_nonneg (by linarith) _
  have hq1 : (p : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (cw Z N p * (p : ℝ) ^ (s - 1))
  have hshift : HasSum (fun e : ℕ => |RoughPlan.u Z N (p ^ (e + 1))| *
      (((p ^ (e + 1) : ℕ) : ℝ)) ^ s) (cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
    have heq : (fun e : ℕ => |RoughPlan.u Z N (p ^ (e + 1))| * (((p ^ (e + 1) : ℕ) : ℝ)) ^ s) =
        fun e : ℕ => cw Z N p * (p : ℝ) ^ (s - 1) * ((p : ℝ) ^ (s - 1)) ^ e := by
      funext e
      exact term_succ hU Z N hp s e
    rw [heq]
    convert hg using 1
    rw [div_eq_mul_inv, mul_assoc]
  have hu1 : |RoughPlan.u Z N 1| = 1 := by rw [(hU.1 Z N).2, abs_one]
  have := (hasSum_nat_add_iff (f := fun e : ℕ => |RoughPlan.u Z N (p ^ e)| *
      (((p ^ e : ℕ) : ℝ)) ^ s) 1).mp hshift
  simpa [hu1, add_comm] using this

/-- (A) The truncated absolute mass with weight `v^s` is at most the Euler product over the
primes `p < V + 1`, for every real `Z`, every `N : ℕ`, every `s < 1` and every `V`. -/
theorem umass_euler (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) {s : ℝ} (hs1 : s < 1) (V : ℕ) :
    ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ s ≤
      ∏ p ∈ (V + 1).primesBelow,
        (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
  set f : ℕ → ℝ := fun v => |RoughPlan.u Z N v| * (v : ℝ) ^ s with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hf1 : f 1 = 1 := by simp [hf, (hU.1 Z N).2]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [hf]
    rw [hU.2.2.1 Z N m n hmn, abs_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => f (p ^ n)) :=
    fun hp => (local_hasSum hU Z N hp hs1).summable
  calc ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ s = ∑ v ∈ Icc 1 V, f v := rfl
    _ ≤ ∏ p ∈ (V + 1).primesBelow, ∑' n : ℕ, f (p ^ n) :=
        trunc_le_euler hf0 hf1 hmul hsum V
    _ = ∏ p ∈ (V + 1).primesBelow,
          (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
        refine prod_congr rfl fun p hp => ?_
        exact (local_hasSum hU Z N (Nat.prime_of_mem_primesBelow hp) hs1).tsum_eq

/-! ## (B) The primes `p ≤ Z` (from `PrimeBounds` (a), (c)) -/

/-- `exp t ≤ 1 + 3 t` on `[0, 1]`. -/
lemma exp_le_one_add (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + 3 * t := by
  have hA := Real.add_one_le_exp (-t)
  have hE : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos t
  nlinarith

/-- For a prime `p`, `0 ≤ s ≤ 1/2`, `s log p ≤ 1`:
`q/(1-q) ≤ 1/p + 3 s (log p / p) + 36 (1/p^2)`, `q = p^{s-1}`. -/
lemma local_bound {p : ℕ} (hp : p.Prime) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2)
    (hsl : s * Real.log p ≤ 1) :
    (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) ≤
      1 / (p : ℝ) + 3 * s * (Real.log p / p) + 36 * (1 / (p : ℝ) ^ 2) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  set r := (p : ℝ) ^ s with hr
  have hq : (p : ℝ) ^ (s - 1) = r / p := Real.rpow_sub_one hp0.ne' s
  have hr_exp : r = Real.exp (s * Real.log p) := by
    rw [hr, Real.rpow_def_of_pos hp0, mul_comm]
  have ht0 : 0 ≤ s * Real.log p := mul_nonneg hs0 hlog0
  have hr1 : r ≤ 1 + 3 * (s * Real.log p) := hr_exp ▸ exp_le_one_add _ ht0 hsl
  have hr3 : r ≤ 3 := by
    rw [hr_exp]
    exact (Real.exp_le_exp.mpr hsl).trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hrpos : 0 < r := Real.rpow_pos_of_pos hp0 s
  have hrsq : r ^ 2 ≤ p := by
    have : r ^ 2 = (p : ℝ) ^ (2 * s) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; ring_nf
    rw [this]
    calc (p : ℝ) ^ (2 * s) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = p := Real.rpow_one _
  have hq34 : r / p ≤ 3 / 4 := by
    rw [div_le_iff₀ hp0]
    nlinarith
  rw [hq]
  have hq0 : 0 ≤ r / p := (div_pos hrpos hp0).le
  have hsplit : r / p / (1 - r / p) ≤ r / p + 4 * (r / p) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hq1 : r / p ≤ 1 / p + 3 * s * (Real.log p / p) := by
    rw [div_le_iff₀ hp0]
    have : (1 / (p : ℝ) + 3 * s * (Real.log p / p)) * p = 1 + 3 * (s * Real.log p) := by
      field_simp
    rw [this]; exact hr1
  have hq2 : (r / p) ^ 2 ≤ 9 * (1 / (p : ℝ) ^ 2) := by
    rw [div_pow, mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  linarith

/-- (B) The small-prime factor, from `PrimeBounds` (a), (c). -/
theorem small_primes (hPB : RoughPlan.PrimeBounds) :
    ∃ K : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ s : ℝ, 0 ≤ s → s * Real.log Z ≤ 1 →
      ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime,
        (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) ≤ K * Real.log Z := by
  obtain ⟨C, hC0, hC⟩ := hPB
  have hT : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  set T := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hTdef
  refine ⟨Real.exp (C + 3 + 3 * C + 36 * T), fun Z hZ s hs0 hsZ => ?_⟩
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hZ3 : (3 : ℝ) ≤ Z := le_trans he2 hZ
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hlogZ2 : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hs2 : s ≤ 1 / 2 := by nlinarith
  obtain ⟨ha, -, hc, -⟩ := hC Z hZ3
  set S := (Icc 1 ⌊Z⌋₊).filter Nat.Prime with hS
  have hmem : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Z := by
    intro p hp
    rw [hS, mem_filter, mem_Icc] at hp
    exact ⟨hp.2, (Nat.le_floor_iff hZ0.le).mp hp.1.2⟩
  have hx : ∀ p ∈ S, (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) ≤
      1 / (p : ℝ) + 3 * s * (Real.log p / p) + 36 * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hpp, hpZ⟩ := hmem p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlp : Real.log p ≤ Real.log Z := Real.log_le_log (by linarith) hpZ
    exact local_bound hpp hs0 hs2 (le_trans (mul_le_mul_of_nonneg_left hlp hs0) hsZ)
  have hx0 : ∀ p ∈ S, 0 ≤ (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) := by
    intro p hp
    obtain ⟨hpp, -⟩ := hmem p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hq1 : (p : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hprod : ∏ p ∈ S, (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) ≤
      Real.exp (∑ p ∈ S, (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp; linarith [hx0 p hp]
    · intro p hp; linarith [Real.add_one_le_exp ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))]
  have hsum2 : ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ T :=
    hT.sum_le_tsum S (fun n _ => by positivity)
  have hsumx : ∑ p ∈ S, (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) ≤
      Real.log (Real.log Z) + (C + 3 + 3 * C + 36 * T) := by
    calc ∑ p ∈ S, (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))
        ≤ ∑ p ∈ S, (1 / (p : ℝ) + 3 * s * (Real.log p / p) + 36 * (1 / (p : ℝ) ^ 2)) :=
          sum_le_sum hx
      _ = ∑ p ∈ S, 1 / (p : ℝ) + 3 * s * ∑ p ∈ S, Real.log p / p +
            36 * ∑ p ∈ S, 1 / (p : ℝ) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
      _ ≤ (Real.log (Real.log Z) + C) + 3 * s * (Real.log Z + C) + 36 * T := by
          have hc' := (abs_le.mp hc).2
          have h3s : 0 ≤ 3 * s := by linarith
          gcongr
          · linarith
      _ ≤ Real.log (Real.log Z) + (C + 3 + 3 * C + 36 * T) := by nlinarith
  calc ∏ p ∈ S, (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))
      ≤ Real.exp (Real.log (Real.log Z) + (C + 3 + 3 * C + 36 * T)) :=
        hprod.trans (Real.exp_le_exp.mpr hsumx)
    _ = Real.exp (C + 3 + 3 * C + 36 * T) * Real.log Z := by
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]

/-! ## (C) The primes above `Z` that divide `N` -/

/-- `Z^ω ≤ N` for `ω` the number of prime factors of `N` above `Z > 0`. -/
lemma pow_card_le {Z : ℝ} (hZ : 0 < Z) {N : ℕ} (hN : 1 ≤ N) :
    Z ^ ((N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ))).card ≤ (N : ℝ) := by
  set S := (N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ)) with hS
  have h1 : Z ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← prod_const]
    apply prod_le_prod₀
    · intro p _; exact hZ.le
    · intro p hp
      rw [hS, mem_filter] at hp
      exact hp.2.le
  have hdvd : ∏ p ∈ S, p ∣ N :=
    (prod_dvd_prod_of_subset S N.primeFactors (fun p => p) (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd N)
  have h2 : ∏ p ∈ S, p ≤ N := Nat.le_of_dvd (by omega) hdvd
  have h3 : ∏ p ∈ S, (p : ℝ) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast h2
  exact h1.trans h3

/-- (C) `2 ω ≤ Z` for `Z ≥ e^2`, `1 ≤ N`, `log N ≤ Z`. -/
lemma omega_two_le {Z : ℝ} (hZ : Real.exp 2 ≤ Z) {N : ℕ} (hN : 1 ≤ N) (hNZ : Real.log N ≤ Z) :
    2 * (((N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ))).card : ℝ) ≤ Z := by
  set S := (N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ)) with hS
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hpow := pow_card_le hZ0 hN
  have hlog : (S.card : ℝ) * Real.log Z ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hZ0 _) hpow
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith

/-! ## (D) The primes above `Z` -/

/-- For a prime `p > Z ≥ e^2`, `0 ≤ s`, `s log Z ≤ 1`, `q = p^{s-1}`:
`c_p q/(1-q) ≤ (2e/Z if p ∣ N, else 0) + 4 p^{-3/2}`. -/
lemma big_local {Z : ℝ} (hZ : Real.exp 2 ≤ Z) (N : ℕ) {p : ℕ} (hp : p.Prime) (hZp : Z < (p : ℝ))
    {s : ℝ} (hs0 : 0 ≤ s) (hsZ : s * Real.log Z ≤ 1) :
    cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) ≤
      (if p ∣ N then 2 * Real.exp 1 / Z else 0) + 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hs2 : s ≤ 1 / 2 := by nlinarith
  have hp0 : (0 : ℝ) < p := lt_trans hZ0 hZp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set q := (p : ℝ) ^ (s - 1) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hp0.le _
  have hqZ : q ≤ Real.exp 1 / Z := by
    have h1 : q ≤ Z ^ (s - 1) := Real.rpow_le_rpow_of_nonpos hZ0 hZp.le (by linarith)
    have h2 : Z ^ (s - 1) = Z ^ s / Z := Real.rpow_sub_one hZ0.ne' s
    have h3 : Z ^ s ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hZ0]
      apply Real.exp_le_exp.mpr
      linarith [mul_comm (Real.log Z) s]
    calc q ≤ Z ^ s / Z := h1.trans h2.le
      _ ≤ Real.exp 1 / Z := div_le_div_of_nonneg_right h3 hZ0.le
  have hZe : 2 * Real.exp 1 ≤ Z := by nlinarith
  have hq12 : q ≤ 1 / 2 := by
    calc q ≤ Real.exp 1 / Z := hqZ
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hZ0]; linarith
  have hfrac : q / (1 - q) ≤ 2 * q := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hpow0 : 0 ≤ ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hp0.le _)
  have hnotle : ¬ (p : ℝ) ≤ Z := not_le.mpr hZp
  unfold cw
  by_cases hdvd : p ∣ N
  · rw [ite_eq_left (Or.inr hdvd), ite_eq_left hdvd, one_mul]
    have : q / (1 - q) ≤ 2 * Real.exp 1 / Z := by
      calc q / (1 - q) ≤ 2 * q := hfrac
        _ ≤ 2 * (Real.exp 1 / Z) := by linarith
        _ = 2 * Real.exp 1 / Z := by ring
    linarith
  · have hnor : ¬ ((p : ℝ) ≤ Z ∨ p ∣ N) := by
      rintro (h | h)
      · exact hnotle h
      · exact hdvd h
    rw [ite_eq_right hnor, ite_eq_right hdvd, zero_add]
    have hq' : q ≤ ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hp0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h32 : (p : ℝ) ^ (3 / 2 : ℝ) = p * (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
    have ha : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp0 _
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    rw [h32]
    calc 1 / ((p : ℝ) - 1) * (q / (1 - q))
        ≤ 1 / ((p : ℝ) - 1) * (2 * ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 2 / (((p : ℝ) - 1) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
          field_simp
      _ ≤ 4 / ((p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = 4 * ((p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv]

/-- (D) The product of the local factors over the primes `Z < p < V + 1` is bounded uniformly. -/
theorem big_primes :
    ∃ B : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z →
      ∀ s : ℝ, 0 ≤ s → s * Real.log Z ≤ 1 → ∀ V : ℕ,
        ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => Z < (p : ℝ)),
          (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) ≤ B := by
  have hT : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set T := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ with hTdef
  refine ⟨Real.exp (Real.exp 1 + 4 * T), fun Z hZ N hN hNZ s hs0 hsZ V => ?_⟩
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hs1 : s < 1 := by nlinarith
  set P := ((V + 1).primesBelow).filter (fun p : ℕ => Z < (p : ℝ)) with hP
  have hmemP : ∀ p ∈ P, p.Prime ∧ Z < (p : ℝ) := by
    intro p hp
    rw [hP, mem_filter, Nat.mem_primesBelow] at hp
    exact ⟨hp.1.2, hp.2⟩
  have hx0 : ∀ p ∈ P, 0 ≤ cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := by
    intro p hp
    obtain ⟨hpp, -⟩ := hmemP p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hq1 : (p : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
    exact mul_nonneg (cw_nonneg Z N hpp)
      (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
  have hprod : ∏ p ∈ P, (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) ≤
      Real.exp (∑ p ∈ P, cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp; linarith [hx0 p hp]
    · intro p hp
      linarith [Real.add_one_le_exp (cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))))]
  -- the primes of `P` dividing `N` are among the prime factors of `N` above `Z`
  have hcard : (((P.filter (fun p : ℕ => p ∣ N)).card : ℕ) : ℝ) ≤
      (((N.primeFactors).filter (fun p : ℕ => Z < (p : ℝ))).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpp, hZp⟩ := hmemP p hp.1
    rw [mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hpp, hp.2, by omega⟩, hZp⟩
  have hom := omega_two_le hZ hN hNZ
  have hsumN : ∑ p ∈ P, (if p ∣ N then 2 * Real.exp 1 / Z else 0) ≤ Real.exp 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc0 : (0 : ℝ) ≤ ((P.filter (fun p : ℕ => p ∣ N)).card : ℝ) := Nat.cast_nonneg _
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc ((P.filter (fun p : ℕ => p ∣ N)).card : ℝ) * (2 * Real.exp 1 / Z)
        = (2 * ((P.filter (fun p : ℕ => p ∣ N)).card : ℝ)) * Real.exp 1 / Z := by ring
      _ ≤ Z * Real.exp 1 / Z := by
          apply div_le_div_of_nonneg_right _ hZ0.le
          apply mul_le_mul_of_nonneg_right _ he0.le
          linarith
      _ = Real.exp 1 := by field_simp
  have hsumT : ∑ p ∈ P, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ T :=
    hT.sum_le_tsum P (fun n _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsum : ∑ p ∈ P, cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) ≤
      Real.exp 1 + 4 * T := by
    calc ∑ p ∈ P, cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))
        ≤ ∑ p ∈ P, ((if p ∣ N then 2 * Real.exp 1 / Z else 0) +
            4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hpp, hZp⟩ := hmemP p hp
          exact big_local hZ N hpp hZp hs0 hsZ
      _ = ∑ p ∈ P, (if p ∣ N then 2 * Real.exp 1 / Z else 0) +
            4 * ∑ p ∈ P, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ Real.exp 1 + 4 * T := by linarith
  exact hprod.trans (Real.exp_le_exp.mpr hsum)

/-! ## (E) Assembly -/

/-- (E) `∑_{1 ≤ v ≤ V} |u v| v^s ≤ K log Z` for `Z ≥ e^2`, `1 ≤ N`, `log N ≤ Z`, `0 ≤ s`,
`s log Z ≤ 1`, every `V`. -/
theorem euler_le (hU : RoughPlan.UPins) (hPB : RoughPlan.PrimeBounds) :
    ∃ K : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z →
      ∀ s : ℝ, 0 ≤ s → s * Real.log Z ≤ 1 → ∀ V : ℕ,
        ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ s ≤ K * Real.log Z := by
  obtain ⟨K, hK⟩ := small_primes hPB
  obtain ⟨B, hB⟩ := big_primes
  refine ⟨B * K, fun Z hZ N hN hNZ s hs0 hsZ V => ?_⟩
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hs1 : s < 1 := by nlinarith
  have hfac0 : ∀ p : ℕ, p.Prime → 0 ≤ (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)) := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hq1 : (p : ℝ) ^ (s - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hF1 : ∀ p : ℕ, p.Prime →
      1 ≤ 1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := fun p hp =>
    le_add_of_nonneg_right (mul_nonneg (cw_nonneg Z N hp) (hfac0 p hp))
  have hE := umass_euler hU Z N hs1 V
  rw [← prod_filter_mul_prod_filter_not ((V + 1).primesBelow) (fun p : ℕ => Z < (p : ℝ))] at hE
  have hbig := hB Z hZ N hN hNZ s hs0 hsZ V
  have hsmall : ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
      (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) ≤ K * Real.log Z := by
    calc ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
          (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))))
        = ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
            (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := by
          refine prod_congr rfl fun p hp => ?_
          rw [mem_filter] at hp
          have hcw : cw Z N p = 1 := by
            unfold cw
            rw [ite_eq_left (Or.inl (not_lt.mp hp.2))]
          rw [hcw, one_mul]
      _ ≤ ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime,
            (1 + (p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))) := by
          apply prod_le_prod_of_subset_of_one_le₀
          · intro p hp
            rw [mem_filter, Nat.mem_primesBelow] at hp
            rw [mem_filter, mem_Icc]
            exact ⟨⟨hp.1.2.one_lt.le, Nat.le_floor (not_lt.mp hp.2)⟩, hp.1.2⟩
          · intro p hp
            rw [mem_filter, Nat.mem_primesBelow] at hp
            linarith [hfac0 p hp.1.2]
          · intro p hp _
            rw [mem_filter] at hp
            linarith [hfac0 p hp.2]
      _ ≤ K * Real.log Z := hK Z hZ s hs0 hsZ
  have hsmall0 : 0 ≤ ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
      (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
    apply prod_nonneg
    intro p hp
    rw [mem_filter, Nat.mem_primesBelow] at hp
    linarith [hF1 p hp.1.2]
  have hbig0 : 0 ≤ ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => Z < (p : ℝ)),
      (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := by
    apply prod_nonneg
    intro p hp
    rw [mem_filter, Nat.mem_primesBelow] at hp
    linarith [hF1 p hp.1.2]
  calc ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ s
      ≤ (∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => Z < (p : ℝ)),
            (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1))))) *
          ∏ p ∈ ((V + 1).primesBelow).filter (fun p : ℕ => ¬ Z < (p : ℝ)),
            (1 + cw Z N p * ((p : ℝ) ^ (s - 1) / (1 - (p : ℝ) ^ (s - 1)))) := hE
    _ ≤ B * (K * Real.log Z) := mul_le_mul hbig hsmall hsmall0 (hbig0.trans hbig)
    _ = B * K * Real.log Z := by ring

/-- `RoughPlan.UMass` from `RoughPlan.UPins` (n26) and `RoughPlan.PrimeBounds` (n28). -/
theorem umass_of (hU : RoughPlan.UPins) (hPB : RoughPlan.PrimeBounds) : RoughPlan.UMass := by
  obtain ⟨K, hK⟩ := euler_le hU hPB
  refine ⟨2 * |K|, fun Z hZ N hN hNZ V => ?_⟩
  have hlogZ : 2 ≤ Real.log Z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hZ
  have hL0 : 0 < Real.log Z := by linarith
  have hσ0 : 0 < 1 / (2 * Real.log Z) := by positivity
  have hσZ : 1 / (2 * Real.log Z) * Real.log Z ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have h2σZ : 1 / Real.log Z * Real.log Z ≤ 1 := by
    rw [div_mul_cancel₀ (1 : ℝ) hL0.ne']
  have h1 := hK Z hZ N hN hNZ (1 / (2 * Real.log Z)) hσ0.le hσZ V
  have h2 := hK Z hZ N hN hNZ (1 / Real.log Z) (by positivity) h2σZ V
  have hKabs := le_abs_self K
  have hKabs0 := abs_nonneg K
  constructor
  · calc ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z))
        ≤ K * Real.log Z := h1
      _ ≤ 2 * |K| * Real.log Z := by nlinarith
  · have hterm : ∀ v ∈ Icc 1 V,
        |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v ≤
          (2 * Real.log Z) * (|RoughPlan.u Z N v| * (v : ℝ) ^ (1 / Real.log Z)) := by
      intro v hv
      have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (mem_Icc.mp hv).1
      have hv0 : (0 : ℝ) < v := by linarith
      have hlog := Real.log_natCast_le_rpow_div v hσ0
      have hA : 0 ≤ |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) :=
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv0.le _)
      have hadd : (v : ℝ) ^ (1 / (2 * Real.log Z)) * (v : ℝ) ^ (1 / (2 * Real.log Z)) =
          (v : ℝ) ^ (1 / Real.log Z) := by
        rw [← Real.rpow_add hv0]
        congr 1
        field_simp
        ring
      calc |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v
          ≤ |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) *
              ((v : ℝ) ^ (1 / (2 * Real.log Z)) / (1 / (2 * Real.log Z))) :=
            mul_le_mul_of_nonneg_left hlog hA
        _ = (2 * Real.log Z) * (|RoughPlan.u Z N v| *
              ((v : ℝ) ^ (1 / (2 * Real.log Z)) * (v : ℝ) ^ (1 / (2 * Real.log Z)))) := by
            field_simp
        _ = (2 * Real.log Z) * (|RoughPlan.u Z N v| * (v : ℝ) ^ (1 / Real.log Z)) := by
            rw [hadd]
    calc ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v
        ≤ ∑ v ∈ Icc 1 V, (2 * Real.log Z) * (|RoughPlan.u Z N v| * (v : ℝ) ^ (1 / Real.log Z)) :=
          sum_le_sum hterm
      _ = (2 * Real.log Z) * ∑ v ∈ Icc 1 V, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / Real.log Z) := by
          rw [mul_sum]
      _ ≤ (2 * Real.log Z) * (K * Real.log Z) := by
          apply mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * |K| * Real.log Z ^ 2 := by nlinarith

end P926

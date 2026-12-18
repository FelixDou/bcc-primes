import HeadPlan602

/-!
# WIns (the paper lines 1031-1035): helper lemmas

Fresh namespace `WIns636`. The frozen file `HeadPlan602` is imported by name and nothing it defines is
restated. These lemmas are used by `WIns636Main.main : PairBound → PairCount → WIns`.

* `supp_bounds` : `η = 0` off `[1,4]`, so `η(n/Y) ≠ 0` gives `Y ≤ n ≤ 4Y`.
* `norm_sig` : `‖σ(n)‖ = 1` for `σ` unimodular at every natural.
* `point_le`, `dprim_le` : for coprime `a, b`, `‖Dprim(a,b)‖ ≤ ηm² · (the PairBound box sum)`.
* `one_sub_w_le` : from `WIn`, if every band prime is `≥ f > 0` and `0 < v0 ≤ V_i`, then
 `1 - w(a,b) ≤ K ((J² + 3J)/2) / (f v0)`.
* `w_first_le` : under the spacing hypothesis of `BHyp` and `w_i ≥ 0`, `w_0 ≤ w_i` for every `i`.
* `band_gt` : every prime of band `i` exceeds `exp(w_i)` (the band description of `BHyp`).
* `gcd_aval` : a product of primes each `> |ν|` (with `ν ≠ 0`) has `Int.gcd` one with `ν`.
-/

namespace WIns636

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- `η` vanishes off `[1,4]`, so `η(n/Y) ≠ 0` gives `Y ≤ n ≤ 4Y`. -/
theorem supp_bounds (η : ℝ → ℝ) (Y n : ℝ) (hY : 0 < Y)
    (hη : ∀ x, (x < 1 ∨ 4 < x) → η x = 0) (hn : η (n / Y) ≠ 0) :
    Y ≤ n ∧ n ≤ 4 * Y := by
  have h1 : 1 ≤ n / Y := by
    by_contra h
    exact hn (hη _ (Or.inl (not_le.mp h)))
  have h2 : n / Y ≤ 4 := by
    by_contra h
    exact hn (hη _ (Or.inr (not_le.mp h)))
  rw [le_div_iff₀ hY, one_mul] at h1
  rw [div_le_iff₀ hY] at h2
  exact ⟨h1, h2⟩

/-- `‖σ(n)‖ = 1` when `σ` is unimodular at every natural. -/
theorem norm_sig (σ : ℕ → ℂ) (hσ : ∀ p : ℕ, ‖σ p‖ = 1) (n : ℕ) : ‖sig σ n‖ = 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p _ => hσ p)

open Classical in
/-- One box point: for `(a,b) = 1` the primitive `Dterm` is dominated by the `PairBound` summand. -/
theorem point_le (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (a b : ℕ) (hab : Nat.Coprime a b)
    (m kk r s : ℤ) :
    ‖(if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then Dterm k L A0 ν α β a b m kk r s else 0)‖ ≤
      ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
        ((if rawQ ν a b m kk r s then 1 else 0) +
          (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
            then 1 else 0) +
          ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖) := by
  have hA : 0 ≤ ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ := by positivity
  have hR : (0 : ℝ) ≤ (if rawQ ν a b m kk r s then 1 else 0) := by
    split_ifs <;> norm_num
  have hC : (0 : ℝ) ≤ (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
      then 1 else 0) := by
    split_ifs <;> norm_num
  have hH : 0 ≤ ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖ := norm_nonneg _
  by_cases hp : Int.gcd m s = 1 ∧ Int.gcd r kk = 1
  · rw [ite_eq_left hp]
    unfold Dterm
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    apply mul_le_mul_of_nonneg_left _ hA
    refine le_trans (norm_sub_le _ _) ?_
    by_cases ht : (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
    · have hc1 : (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
          then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hab, ht⟩
      rw [ite_eq_left ht, norm_one]
      linarith
    · rw [ite_eq_right ht, norm_zero]
      linarith
  · rw [ite_eq_right hp, norm_zero]
    exact mul_nonneg hA (by linarith)

open Classical in
/-- For `(a,b) = 1` and `|η| ≤ ηm`: `‖Dprim(a,b)‖ ≤ ηm²` times the `PairBound` box sum. -/
theorem dprim_le (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N ηm : ℝ) (a b : ℕ)
    (hab : Nat.Coprime a b) (hη : ∀ x, |k.η x| ≤ ηm) :
    ‖Dprim k L A0 ν α β M N a b‖ ≤ ηm ^ 2 *
      (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
            ((if rawQ ν a b m kk r s then 1 else 0) +
              (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
                then 1 else 0) +
              ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖)) := by
  unfold Dprim
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have h1 : |k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y)| ≤ ηm ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hη _) (hη _) (abs_nonneg _) hηm
  refine mul_le_mul h1 ?_ (norm_nonneg _) (sq_nonneg _)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun kk _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
  exact point_le k L A0 ν α β a b hab m kk r s

/-- From `WIn`: if every band prime is at least `f > 0` and `0 < v0 ≤ V_i`, then
`1 - w(a,b) ≤ K ((J² + 3J)/2) (1/(f v0))`. -/
theorem one_sub_w_le (hW : WIn) (X : Data) (a b : Tup X) (f v0 : ℝ) (hf : 0 < f) (hv0 : 0 < v0)
    (hV : ∀ i : Fin X.K, v0 ≤ Vb X i) (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, f ≤ (p : ℝ)) :
    1 - wAB X a b ≤ (X.K : ℝ) * (((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (f * v0))) := by
  obtain ⟨_, _, h⟩ := hW X a b
  refine le_trans h ?_
  have hJ : 0 ≤ (X.J : ℝ) := Nat.cast_nonneg _
  have hJJ : 0 ≤ (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 := by
    rcases Nat.eq_zero_or_pos X.J with h0 | h0
    · rw [h0]
      simp
    · have h1 : (1 : ℝ) ≤ X.J := by exact_mod_cast h0
      have h2 : 0 ≤ (X.J : ℝ) - 1 := by linarith
      have h3 : 0 ≤ (X.J : ℝ) * ((X.J : ℝ) - 1) := mul_nonneg hJ h2
      linarith
  have hterm : ∀ i : Fin X.K,
      (X.J : ℝ) * (1 / ((a i).1 * Vb X i) + 1 / ((b i).1 * Vb X i)) +
          (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2 ≤
        ((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (f * v0)) := by
    intro i
    have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
    have hone : ∀ p ∈ P X i, 1 / ((p : ℝ) * Vb X i) ≤ 1 / (f * v0) := by
      intro p hp
      apply one_div_le_one_div_of_le (mul_pos hf hv0)
      exact mul_le_mul (hP i p hp) (hV i) hv0.le (le_trans hf.le (hP i p hp))
    have ha := hone _ (a i).2
    have hb := hone _ (b i).2
    have hsum1 : ∑ p ∈ P X i, 1 / ((p : ℝ) * Vb X i) = 1 := by
      have h1 : ∑ p ∈ P X i, 1 / ((p : ℝ) * Vb X i) = (∑ p ∈ P X i, (1 : ℝ) / p) / Vb X i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [div_div]
      rw [h1]
      exact div_self hVi.ne'
    have hsq : ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2 ≤ 1 / (f * v0) := by
      calc ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2
          ≤ ∑ p ∈ P X i, 1 / (f * v0) * (1 / ((p : ℝ) * Vb X i)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le hf (hP i p hp)
            have h2 : 0 ≤ 1 / ((p : ℝ) * Vb X i) := by positivity
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hone p hp) h2
        _ = 1 / (f * v0) := by rw [← Finset.mul_sum, hsum1, mul_one]
    have e1 := mul_le_mul_of_nonneg_left (add_le_add ha hb) hJ
    have e2 := mul_le_mul_of_nonneg_left hsq hJJ
    have e3 : (X.J : ℝ) * (1 / (f * v0) + 1 / (f * v0)) +
        (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * (1 / (f * v0)) =
        ((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (f * v0)) := by ring
    linarith
  calc _ ≤ ∑ i : Fin X.K, ((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (f * v0)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Under the spacing hypothesis of `BHyp` (`c ≥ 2`) and `w_i ≥ 0`, the zeroth band parameter is the
least: `w_0 ≤ w_i` for every `i`, where `0` is the index used by `BFirst`. -/
theorem w_first_le (K0 : ℕ) (hK0 : 1 ≤ K0) (c : ℝ) (X : Data) (hX : X.K = K0) (hc : 2 ≤ c)
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hw0 : ∀ i : Fin X.K, 0 ≤ X.w i) :
    ∀ i : Fin X.K, X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) ≤ X.w i := by
  have key : ∀ n : ℕ, ∀ hn : n < X.K,
      X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) ≤ X.w ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact le_of_eq (congrArg X.w (Fin.ext rfl))
    | succ n ih =>
      intro hn
      have hn' : n < X.K := by omega
      have h1 := ih hn'
      have h2 := hsp ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl
      have h3 := hw0 ⟨n, hn'⟩
      have h4 : X.w ⟨n, hn'⟩ ≤ 8 * c * X.w ⟨n, hn'⟩ := by nlinarith
      linarith
  intro i
  exact key i.1 i.2

/-- Every prime of band `i` exceeds `exp(w_i)`, from the band description of `BHyp`. -/
theorem band_gt (X : Data) (c : ℝ)
    (hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) : Real.exp (X.w i) < (p : ℝ) := by
  have h1 : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  rw [hband i] at h1
  exact (Finset.mem_filter.mp h1).2.2

/-- A product of one prime from each band, each prime larger than `|ν|`, is coprime to `ν ≠ 0`. -/
theorem gcd_aval (X : Data) (a : Tup X) (ν : ℤ) (hν : ν ≠ 0)
    (hbig : ∀ i : Fin X.K, |(ν : ℝ)| < ((a i).1 : ℝ)) :
    Int.gcd (aval a : ℤ) ν = 1 := by
  have hcop : Nat.Coprime (aval a) ν.natAbs := by
    unfold aval
    refine Nat.Coprime.prod_left fun i _ => ?_
    have hp : (a i).1.Prime := (Finset.mem_filter.mp (a i).2).2
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_
    have hpos : 0 < ν.natAbs := Int.natAbs_pos.mpr hν
    have hle : (a i).1 ≤ ν.natAbs := Nat.le_of_dvd hpos hd
    have hle' : ((a i).1 : ℝ) ≤ (ν.natAbs : ℝ) := by exact_mod_cast hle
    have hcast : (ν.natAbs : ℝ) = |(ν : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [hbig i]
  show Nat.gcd (aval a : ℤ).natAbs ν.natAbs = 1
  rw [Int.natAbs_natCast]
  exact hcop

end WIns636

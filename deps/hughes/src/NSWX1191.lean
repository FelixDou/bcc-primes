import NoShiuPlan

/-!
# NSWX1191: `NoShiuPlan.WXTau` (local build only)

Step (1). Under `CofPlan.BandHyp` with `c ≥ 2` the bands are pairwise disjoint: a nonempty band has `w_i > 0`, and
then `c w_i < w_j` for every later `j` (`w_(k+1) ≥ 8 c w_k`), so `exp(c w_i) < exp(w_j)`. Distinct tuples then have
distinct products (the injectivity argument of Cofactor's FbBound951, `tuple_product_injective`, with
`aval` in place of `TypeI.av`), each a divisor of `N ≥ 1`. Uses no other node.
-/

namespace NSWX1191

open Dirty EngineEnd Finset

/-- A prime of a band lies in `(exp w_i, exp(c w_i)]`, and then `w_i > 0`. -/
theorem mem_band (c θ Cflat x : ℝ) (X : Data) (hc : 2 ≤ c) (hB : CofPlan.BandHyp c θ Cflat x X)
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
    Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) ∧ 0 < X.w i := by
  obtain ⟨h1, -, -, -⟩ := hB
  have hp' := hp
  unfold P at hp'
  rw [Finset.mem_filter, h1 i, Finset.mem_filter, Finset.mem_range] at hp'
  obtain ⟨⟨hlt, -, hexp⟩, hprime⟩ := hp'
  have hle : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by omega
  have hpR : (p : ℝ) ≤ Real.exp (c * X.w i) :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
  have hcw : 0 < c * X.w i := by
    by_contra hneg
    push_neg at hneg
    have : Real.exp (c * X.w i) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hneg
    linarith
  have hw : 0 < X.w i := by
    by_contra hneg
    push_neg at hneg
    have : c * X.w i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    linarith
  exact ⟨hexp, hpR, hw⟩

/-- `c w_i < w_j` for `i < j` once `w_i > 0`. -/
theorem w_step (c θ Cflat x : ℝ) (X : Data) (hc : 2 ≤ c) (hB : CofPlan.BandHyp c θ Cflat x X) :
    ∀ d : ℕ, ∀ i j : Fin X.K, (j : ℕ) = (i : ℕ) + 1 + d → 0 < X.w i → c * X.w i < X.w j := by
  obtain ⟨-, h2, -, -⟩ := hB
  intro d
  induction d with
  | zero =>
    intro i j hij hw
    have h := h2 i j (by omega)
    have : c * X.w i < 8 * c * X.w i := by nlinarith
    linarith
  | succ d ih =>
    intro i j hij hw
    have hk : (i : ℕ) + 1 + d < X.K := by omega
    let k : Fin X.K := ⟨(i : ℕ) + 1 + d, hk⟩
    have hik := ih i k rfl hw
    have hcw : 0 < c * X.w i := by nlinarith
    have hwk : 0 < X.w k := by linarith
    have h := h2 k j (by simp only [k]; omega)
    have : X.w k ≤ 8 * c * X.w k := by nlinarith
    linarith

/-- Under `BandHyp` with `c ≥ 2` the bands are pairwise disjoint. -/
theorem band_disjoint (c θ Cflat x : ℝ) (X : Data) (hc : 2 ≤ c) (hB : CofPlan.BandHyp c θ Cflat x X) :
    ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j) := by
  have key : ∀ i j : Fin X.K, (i : ℕ) < (j : ℕ) → Disjoint (P X i) (P X j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨-, hpi2, hwi⟩ := mem_band c θ Cflat x X hc hB i p hpi
    obtain ⟨hpj1, -, -⟩ := mem_band c θ Cflat x X hc hB j p hpj
    have hstep := w_step c θ Cflat x X hc hB ((j : ℕ) - (i : ℕ) - 1) i j (by omega) hwi
    have : Real.exp (c * X.w i) < Real.exp (X.w j) := Real.exp_lt_exp.mpr hstep
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- Distinct tuples have distinct products when the bands are disjoint. -/
theorem aval_injective (X : Data) (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) :
    Function.Injective (@aval X) := by
  classical
  intro a b hab
  funext i
  apply Subtype.ext
  have hai : (a i).val.Prime := (Finset.mem_filter.mp (a i).property).2
  have hadvd : (a i).val ∣ aval a := Finset.dvd_prod_of_mem _ (mem_univ i)
  rw [hab] at hadvd
  obtain ⟨j, _, hj⟩ := (hai.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hadvd
  have hbj : (b j).val.Prime := (Finset.mem_filter.mp (b j).property).2
  have hp : (a i).val = (b j).val := (Nat.prime_dvd_prime_iff_eq hai hbj).mp hj
  have hij : i = j := by
    by_contra hne
    have hd := Finset.disjoint_left.mp (hdis i j hne)
    have hm : (a i).val ∈ P X j := hp ▸ (b j).property
    exact hd (a i).property hm
  subst j
  exact hp

theorem wxTau : NoShiuPlan.WXTau := by
  classical
  intro c θ Cflat x X hc hB N hN
  have hdis := band_disjoint c θ Cflat x X hc hB
  have hN0 : N.toNat ≠ 0 := by omega
  have hsum : CofPlan.WX X N = ((univ.filter (fun a : Tup X => ((aval a : ℕ) : ℤ) ∣ N)).card : ℝ) := by
    unfold CofPlan.WX
    rw [← Finset.sum_filter]
    simp
  have hcard : (univ.filter (fun a : Tup X => ((aval a : ℕ) : ℤ) ∣ N)).card ≤ N.toNat.divisors.card := by
    apply Finset.card_le_card_of_injOn (@aval X)
    · intro a ha
      have hdvd : ((aval a : ℕ) : ℤ) ∣ N := (Finset.mem_filter.mp ha).2
      have h2 : aval a ∣ N.natAbs := Int.natCast_dvd.mp hdvd
      have h3 : N.natAbs = N.toNat := by omega
      rw [h3] at h2
      exact Nat.mem_divisors.mpr ⟨h2, hN0⟩
    · exact (aval_injective X hdis).injOn
  rw [hsum]
  exact_mod_cast hcard

end NSWX1191

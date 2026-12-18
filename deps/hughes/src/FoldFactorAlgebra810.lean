import ArcsFoldPlan

open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd

namespace FoldProof810

lemma factor_band_mem_bounds {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : ArcsFold.Dirty.Data} {hX : X.K = K0} {k : ArcsFold.Dirty.Kern}
    (hB : ArcsFold.Engine.BHyp K0 hK0 c κ Cflat cY L X hX k)
    {i : Fin X.K} {p : ℕ} (hp : p ∈ ArcsFold.Dirty.P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp' := (Finset.mem_filter.mp hp).1
  rw [hB.1 i] at hp'
  rcases Finset.mem_filter.mp hp' with ⟨hr, hpr, hlo⟩
  exact ⟨hpr, hlo, (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans
    (Nat.floor_le (Real.exp_pos _).le)⟩


lemma phase_norm {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(a : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp

lemma phase_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun t : ℝ => (a : ℂ) ^ ((t : ℂ) * I)) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp_rw [Complex.cpow_def_of_ne_zero ha']
  fun_prop

lemma finite_monotone {k : ℕ} {f : Fin k → ℝ}
    (hf : ∀ i j : Fin k, (i : ℕ) + 1 = (j : ℕ) → f i ≤ f j) : Monotone f := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ k => exact Fin.monotone_iff_le_succ.mpr (fun i => hf _ _ rfl)

lemma band_separation {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern} (hc : 2 ≤ c) (hCf : 0 ≤ Cflat)
    (hL : 1 ≤ L) (hB : BHyp K0 hK0 c κ Cflat cY L X hX k) :
    ∀ i j : Fin X.K, i < j → c * X.w i ≤ X.w j := by
  have hw : ∀ i, 0 ≤ X.w i := fun i =>
    (mul_nonneg hCf (Real.log_nonneg hL)).trans (hB.2.2.1 i)
  have hm : Monotone X.w := finite_monotone (fun i j hij => by
    have := hB.2.1 i j hij
    nlinarith [hw i])
  intro i j hij
  let r : Fin X.K := ⟨i.val + 1, by have := j.isLt; exact lt_of_le_of_lt (Nat.succ_le_of_lt hij) this⟩
  have hstep := hB.2.1 i r rfl
  have hrj : r ≤ j := Nat.succ_le_of_lt hij
  have := hm hrj
  nlinarith [hw i]

lemma tuple_injective {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern} (hc : 2 ≤ c) (hCf : 0 ≤ Cflat)
    (hL : 1 ≤ L) (hB : BHyp K0 hK0 c κ Cflat cY L X hX k) (b : Tup X) :
    Function.Injective (fun i => (b i).val) := by
  intro i j heq
  by_contra hne
  have key : ∀ i j : Fin X.K, i < j → (b i).val < (b j).val := by
    intro i j hij
    have hi := (factor_band_mem_bounds hB (b i).property).2.2
    have hj := (factor_band_mem_bounds hB (b j).property).2.1
    have hs := Real.exp_le_exp.mpr (band_separation hc hCf hL hB i j hij)
    exact_mod_cast hi.trans_lt (hs.trans_lt hj)
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (ne_of_lt (key i j hij)) heq
  · exact (ne_of_gt (key j i hji)) heq

lemma tuple_prime {X : Data} (b : Tup X) (i : Fin X.K) : (b i).val.Prime :=
  (Finset.mem_filter.mp (b i).property).2

lemma tuple_pos {X : Data} (b : Tup X) : 0 < aval b := by
  exact Finset.prod_pos (fun i _ => (tuple_prime b i).pos)

lemma sig_tuple {X : Data} (b : Tup X) (hb : Function.Injective (fun i => (b i).val))
    (ρ : ℕ → ℂ) : sig ρ (aval b) = ∏ i, ρ (b i).val := by
  classical
  have himg : (∏ p ∈ Finset.univ.image (fun i => (b i).val), p) = aval b := by
    rw [Finset.prod_image (fun _ _ _ _ h => hb h)]
    rfl
  have hp : ∀ p ∈ Finset.univ.image (fun i => (b i).val), Nat.Prime p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact tuple_prime b i
  rw [sig, ← himg, Nat.primeFactors_prod hp, Finset.prod_image (fun _ _ _ _ h => hb h)]

lemma nat_prod_cpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, a i : ℕ) : ℂ) ^ z = ∏ i ∈ s, (a i : ℂ) ^ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
        Finset.prod_insert hi, ih]

lemma tuple_factor_sum {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val)) (t : ℝ) :
    (∑ b : Tup X, sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ)) =
      ∏ i : Fin X.K, ∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ) := by
  classical
  have hterm : ∀ b : Tup X,
      sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ) =
        ∏ i, ρ (b i).val * ((b i).val : ℂ) ^ ((t : ℂ) * I) / ((b i).val : ℂ) := by
    intro b
    rw [sig_tuple b (hinj b), aval, nat_prod_cpow, Nat.cast_prod,
      Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin X.K) (p : {p // p ∈ P X i}) =>
    ρ p.val * (p.val : ℂ) ^ ((t : ℂ) * I) / (p.val : ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  exact Finset.sum_coe_sort (P X i) (fun (p : ℕ) => ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ))

lemma band_sum_norm {X : Data} (ρ : ℕ → ℂ) (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    (i : Fin X.K) (t : ℝ) :
    ‖∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ ≤ Vb X i := by
  calc
    _ ≤ ∑ p ∈ P X i, ‖ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      rw [norm_div, norm_mul, show ‖(p : ℂ) ^ ((t : ℂ) * I)‖ = 1 by
        exact phase_norm hp0 t, mul_one, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hρ p) hp0.le

lemma normalized_band_norm {X : Data} (ρ : ℕ → ℂ) (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    (i : Fin X.K) (t : ℝ) :
    ‖((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
      ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ ≤ 1 := by
  have hv : 0 ≤ Vb X i := Finset.sum_nonneg (fun p _ => by positivity)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  calc
    _ ≤ (Vb X i)⁻¹ * Vb X i :=
      mul_le_mul_of_nonneg_left (band_sum_norm ρ hρ i t) (inv_nonneg.mpr hv)
    _ ≤ 1 := by
      by_cases hz : Vb X i = 0
      · simp [hz]
      · rw [inv_mul_cancel₀ hz]


end FoldProof810

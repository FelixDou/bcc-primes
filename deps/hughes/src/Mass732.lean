import MsPlan
namespace PrimProbe732
open Finset
noncomputable def halfWeight : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv_rev, mul_comm]

lemma halfWeight_small {p : ℕ} (hp : p.Prime) : ‖halfWeight p‖ < 1 := by
  change ‖(Real.sqrt p)⁻¹‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_lt_one₀ (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos))]
  have ht := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
    (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  simpa using ht

lemma half_factor_le {p : ℕ} (hp : p.Prime) :
    (1 - halfWeight p)⁻¹ ≤ (p:ℝ)^2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
  have hslo : (4/3:ℝ) ≤ Real.sqrt p := by nlinarith
  have hsp : 0 < Real.sqrt p := by linarith
  have hinv : (Real.sqrt p)⁻¹ ≤ (3/4:ℝ) := (inv_le_iff_one_le_mul₀ hsp).mpr (by linarith)
  change (1 - (Real.sqrt p)⁻¹)⁻¹ ≤ (p:ℝ)^2
  have hden : 0 < 1 - (Real.sqrt p)⁻¹ := by linarith
  have hfour : (1 - (Real.sqrt p)⁻¹)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hden).mpr (by linarith)
  exact hfour.trans (by nlinarith)

lemma half_product (q : ℕ) (hq : 0 < q) :
    ∏ p ∈ q.primeFactors with p.Prime, (1 - halfWeight p)⁻¹ ≤ (q:ℝ)^2 := by
  have hf : q.primeFactors.filter Nat.Prime = q.primeFactors := by
    apply filter_eq_self.mpr
    intro p hp; exact Nat.prime_of_mem_primeFactors hp
  rw [hf]
  calc
    ∏ p ∈ q.primeFactors, (1-halfWeight p)⁻¹ ≤ ∏ p ∈ q.primeFactors, (p:ℝ)^2 := by
      apply prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        have hh := halfWeight_small (Nat.prime_of_mem_primeFactors hp)
        have hval : halfWeight p ≤ ‖halfWeight p‖ := le_abs_self _
        linarith
      · intro p hp; exact half_factor_le (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ q.primeFactors, (p:ℝ))^2 := by rw [prod_pow]
    _ ≤ (q:ℝ)^2 := by
      have hn := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
      have hr : (∏ p ∈ q.primeFactors, (p:ℝ)) ≤ (q:ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast hn
      have hnon : 0 ≤ ∏ p ∈ q.primeFactors, (p:ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      nlinarith

lemma half_mass (q : ℕ) (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ∣ q) :
    ∑ n ∈ s, (Real.sqrt n)⁻¹ ≤ (q:ℝ)^2 := by
  classical
  have hmem : ∀ n ∈ s, n ∈ Nat.factoredNumbers q.primeFactors := by
    intro n hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (hs n hn).1
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, (hs n hn).2 p hp, Nat.ne_of_gt hq⟩
  let t : Finset (Nat.factoredNumbers q.primeFactors) :=
    s.attach.image (fun n => ⟨n.1, hmem n.1 n.2⟩)
  have he : ∑ n ∈ s, (Real.sqrt n)⁻¹ = ∑ n ∈ t, halfWeight n := by
    dsimp [t]
    rw [sum_image]
    · exact (sum_attach s (fun n => (Real.sqrt n)⁻¹)).symm
    · intro a ha b hb hab; exact Subtype.ext (congrArg (fun z : Nat.factoredNumbers q.primeFactors => (z : ℕ)) hab)
  rw [he]
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := halfWeight) halfWeight_small q.primeFactors).2
  apply le_trans _ (half_product q hq)
  exact sum_le_hasSum t (fun n _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) hsum

end PrimProbe732

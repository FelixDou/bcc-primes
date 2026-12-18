import R2
import Moduli2LargeCount1527

/-!
# A squarefree subfamily of BCC primes

The size comparison for the last prime is adapted from
Moduli2LargeCount1527.lean, Scott D. Hughes, chowla-shifted-primes-lean
v1.0.0. Copyright 2026 Scott D. Hughes, licensed under Apache 2.0.
We select the residue classes, determine the prime factor set of the shift,
and count the resulting distinct primes.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BCC.Counting

open Finset Filter ModuliPlan Moduli2Plan Moduli2LargeCount1527
open scoped Classical

/-- The prime factors of the shift are all distinct. -/
noncomputable def family (k : ℕ) (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter fun p =>
    p.Prime ∧ (∀ q ∈ (p+2).primeFactors, q%4 = 3) ∧
      Squarefree (p+2) ∧ (p+2).primeFactors.card = k

noncomputable def selected (N : ℕ) (x : ℝ) : Finset (Tuples N 1 x × ℕ) :=
  (pairSet N 1 x).filter fun z => (∀ i, (z.1 i).val % 4 = 3) ∧ z.2 % 4 = 3

lemma large_cofactor {N : ℕ} {κ x : ℝ} (hx1 : 1 ≤ x)
    (hL4 : 4 * ∑ i, w N κ x i ≤ Real.log x)
    {z : Tuples N κ x × ℕ} (hz : z ∈ pairSet N κ x) :
    ∀ i p, p ∈ Moduli.band 2 (w N κ x i) → p < z.2 := by
  have hxpos : 0 < x := by linarith
  obtain ⟨_,hpos,hlo,_,_⟩ := pair_facts hz
  intro i p hp
  -- `p ≤ exp (2 σ) < h`
  have hpw : (p : ℝ) ≤ Real.exp (2 * ∑ i, w N κ x i) := by
    have h1 := (band_bounds' hp).2
    have h2 : w N κ x i ≤ ∑ j, w N κ x j :=
      Finset.single_le_sum (fun j _ => w_nonneg' N κ hx1 j) (Finset.mem_univ i)
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have ha := tupleProd_le_exp z.1
  have hmulR : ((tupleProd z.1 * z.2 : ℕ) : ℝ) = (tupleProd z.1 : ℝ) * (z.2 : ℝ) := by
    push_cast; ring
  have hsubR : ((tupleProd z.1 * z.2 - 2 : ℕ) : ℝ) = ((tupleProd z.1 * z.2 : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub hpos.le, Nat.cast_ofNat]
  have hxlt : x < (tupleProd z.1 : ℝ) * (z.2 : ℝ) := by
    rw [← hmulR]
    linarith
  have hle1 : (tupleProd z.1 : ℝ) * (z.2 : ℝ) ≤ Real.exp (2 * ∑ i, w N κ x i) * (z.2 : ℝ) :=
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
  have hexp4 : Real.exp (2 * ∑ i, w N κ x i) * Real.exp (2 * ∑ i, w N κ x i) ≤ x := by
    rw [← Real.exp_add]
    calc Real.exp (2 * ∑ i, w N κ x i + 2 * ∑ i, w N κ x i) ≤ Real.exp (Real.log x) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = x := Real.exp_log hxpos
  have hlt : Real.exp (2 * ∑ i, w N κ x i) < (z.2 : ℝ) :=
    lt_of_mul_lt_mul_left (by linarith) (Real.exp_pos _).le
  exact_mod_cast hpw.trans_lt hlt

/-- Identify all prime factors and their number using the disjoint bands. -/
lemma structure_of_pair {N : ℕ} {x : ℝ} (hx : 1 ≤ x)
    {z : Tuples N 1 x × ℕ} (hp : z.2.Prime)
    (hl : ∀ i p, p ∈ Moduli.band 2 (w N 1 x i) → p < z.2) :
    Squarefree (tupleProd z.1 * z.2) ∧
      (tupleProd z.1 * z.2).primeFactors.card = N+2 := by
  let f : Fin (N+1) → ℕ := fun i => (z.1 i).val
  have hf (i) : (f i).Prime := (mem_filter.mp (z.1 i).property).2.1
  have hi : Function.Injective f := by
    intro i j he
    by_contra hij
    have hm : f i ∈ Moduli.band 2 (w N 1 x j) := he.symm ▸ (z.1 j).property
    exact disjoint_left.mp (bands_disjoint' N 1 hx i j hij) (z.1 i).property hm
  have hn : z.2 ∉ univ.image f := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact (hl i (f i) (z.1 i).property).ne he
  let s := insert z.2 (univ.image f)
  have hs : ∀ p ∈ s, p.Prime := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hf i
  have heq : tupleProd z.1 * z.2 = ∏ p ∈ s, p := by
    rw [show s = insert z.2 (univ.image f) from rfl, prod_insert hn, prod_image hi.injOn, mul_comm]
    rfl
  rw [heq,Nat.primeFactors_prod hs]
  constructor
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p h1 q h2 hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p h1) (hs q h2)).mpr hpq)
    · intro p h1
      exact (hs p h1).squarefree
  · simp only [s, card_insert_of_notMem hn, card_image_of_injective _ hi, card_univ,
      Fintype.card_fin]

lemma distinct {N : ℕ} {x : ℝ} (hx : 1 ≤ x) (hL : 4 * ∑ i, w N 1 x i ≤ Real.log x) :
    (selected N x).card ≤ (family (N+2) x).card := by
  apply card_le_card_of_injOn (fun z : Tuples N 1 x × ℕ => tupleProd z.1 * z.2 - 2)
  · intro z hz
    obtain ⟨hz',hu,hh3⟩ := mem_filter.mp (mem_coe.mp hz)
    obtain ⟨hh,hpos,hlo,hhi,hpp⟩ := pair_facts hz'
    have hs := structure_of_pair hx hh (large_cofactor hx hL hz')
    rw [mem_coe, family, mem_filter, mem_Ioc]
    refine ⟨⟨(Nat.floor_lt (by linarith : 0 ≤ x)).mpr hlo, Nat.le_floor hhi⟩,hpp,?_⟩
    rw [Nat.sub_add_cancel hpos.le]
    exact ⟨OMA.R_arxiv_2401_00270_R2.factors_ok (fun i => (z.1 i).val)
      (fun i => (mem_filter.mp (z.1 i).property).2.1) hu hh hh3, hs⟩
  · refine (Moduli2Aux1517.band_shifted_pair_injOn (bands_disjoint' N 1 hx)).mono ?_
    intro z hz
    have hz' := (mem_filter.mp (mem_coe.mp hz)).1
    obtain ⟨hh,hpos,_,_,_⟩ := pair_facts hz'
    exact ⟨hh,large_cofactor hx hL hz',hpos.le⟩

end BCC.Counting

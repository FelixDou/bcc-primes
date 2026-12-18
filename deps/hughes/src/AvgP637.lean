import Mathlib
import HeadPlan602

/-!
# Avg (the paper line 902) through the gate: `EngineHeadPlan.Avg`.

Fresh namespace `AvgP637`; the frozen `HeadPlan602` is imported by name and nothing is restated.
Route (n52; the written proof n80, L1-L9):
* `disc_mid`: a point of the closed unit disc is the mean of two points of the unit circle.
* `norm_le_of_mid`: if `a = (b + c) / 2` then `‖a‖ ≤ ‖b‖` or `‖a‖ ≤ ‖c‖`.
* `sig_update_mem`, `sig_update_notMem`: `sig` after changing one coordinate (`sig τ n` is a product
 over the Finset `n.primeFactors`, so each prime occurs at most once).
* `term_mid`: for coprime `n, m` (disjoint prime-factor sets), `τ ↦ sig τ n * conj (sig τ m) * D`
 satisfies the midpoint identity in every coordinate.
* `copSum_mid`: so does `copSum` (finite double sum, the coprimality `if`, a constant factor).
* `mid_induct`: induction over a finite set of coordinates, for an abstract `F` with the midpoint
 identity.
* `copSum_congr`: `copSum` reads `τ` only on the finite set `S0 X` of primes dividing some `aval a`.
* `main : EngineHeadPlan.Avg`: run `mid_induct` on `S0 X`, then put `σ = 1` off `S0 X`.
-/

namespace AvgP637

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead Function

/-- L1: a point of the closed unit disc is the mean of two points of the unit circle. -/
theorem disc_mid (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ z = (u + v) / 2 := by
  by_cases h0 : z = 0
  · refine ⟨1, -1, by simp, by simp, ?_⟩
    rw [h0]; ring
  · have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have hr2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hs2 : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by linarith)
    have hrC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hwn : ‖z / ((‖z‖ : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z)]
      exact div_self hrpos.ne'
    have hwr : z / ((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ) = z := div_mul_cancel₀ z hrC
    refine ⟨z / ((‖z‖ : ℝ) : ℂ) * (((‖z‖ : ℝ) : ℂ) + ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I),
      z / ((‖z‖ : ℝ) : ℂ) * (((‖z‖ : ℝ) : ℂ) + ((-Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I),
      ?_, ?_, ?_⟩
    · rw [norm_mul, hwn, Complex.norm_add_mul_I, hs2,
        show ‖z‖ ^ 2 + (1 - ‖z‖ ^ 2) = 1 by ring, Real.sqrt_one, one_mul]
    · rw [norm_mul, hwn, Complex.norm_add_mul_I, neg_sq, hs2,
        show ‖z‖ ^ 2 + (1 - ‖z‖ ^ 2) = 1 by ring, Real.sqrt_one, one_mul]
    · have hsum : z / ((‖z‖ : ℝ) : ℂ) *
            (((‖z‖ : ℝ) : ℂ) + ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) +
          z / ((‖z‖ : ℝ) : ℂ) *
            (((‖z‖ : ℝ) : ℂ) + ((-Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) =
          2 * (z / ((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hsum, hwr]; ring

/-- L2: if `a` is the mean of `b` and `c`, then `‖a‖` is at most one of `‖b‖`, `‖c‖`. -/
theorem norm_le_of_mid {a b c : ℂ} (h : a = (b + c) / 2) : ‖a‖ ≤ ‖b‖ ∨ ‖a‖ ≤ ‖c‖ := by
  have h2 : ‖a‖ ≤ (‖b‖ + ‖c‖) / 2 := by
    have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h, norm_div, hn2]
    have := norm_add_le b c
    linarith
  rcases le_total ‖b‖ ‖c‖ with hbc | hbc
  · right; linarith
  · left; linarith

/-- L4: changing a coordinate outside `n.primeFactors` does not change `sig _ n`. -/
theorem sig_update_notMem (τ : ℕ → ℂ) {p n : ℕ} (h : p ∉ n.primeFactors) (z : ℂ) :
    sig (update τ p z) n = sig τ n := by
  unfold sig
  exact Finset.prod_update_of_notMem h τ z

/-- L4: changing a coordinate inside `n.primeFactors`: the new value appears exactly once. -/
theorem sig_update_mem (τ : ℕ → ℂ) {p n : ℕ} (h : p ∈ n.primeFactors) (z : ℂ) :
    sig (update τ p z) n = z * ∏ q ∈ n.primeFactors.erase p, τ q := by
  unfold sig
  rw [← Finset.mul_prod_erase _ _ h, update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  exact update_of_ne (Finset.ne_of_mem_erase hq) z τ

/-- L5: one coprime term satisfies the midpoint identity in the coordinate `p`. -/
theorem term_mid (τ : ℕ → ℂ) (p n m : ℕ) (hnm : Nat.Coprime n m) (D u v : ℂ) :
    sig (update τ p ((u + v) / 2)) n * (starRingEnd ℂ) (sig (update τ p ((u + v) / 2)) m) * D =
      (sig (update τ p u) n * (starRingEnd ℂ) (sig (update τ p u) m) * D +
        sig (update τ p v) n * (starRingEnd ℂ) (sig (update τ p v) m) * D) / 2 := by
  by_cases hn : p ∈ n.primeFactors
  · have hm : p ∉ m.primeFactors := Finset.disjoint_left.mp hnm.disjoint_primeFactors hn
    simp only [sig_update_mem τ hn, sig_update_notMem τ hm]
    ring
  · simp only [sig_update_notMem τ hn]
    by_cases hm : p ∈ m.primeFactors
    · simp only [sig_update_mem τ hm, map_mul, map_div₀, map_add, map_ofNat]
      ring
    · simp only [sig_update_notMem τ hm]
      ring

/-- L6: `copSum` satisfies the midpoint identity in every coordinate. -/
theorem copSum_mid (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ)
    (τ : ℕ → ℂ) (p : ℕ) (u v : ℂ) :
    copSum X k L A0 ν M N (update τ p ((u + v) / 2)) α β =
      (copSum X k L A0 ν M N (update τ p u) α β + copSum X k L A0 ν M N (update τ p v) α β) / 2 := by
  have key : ∀ a b : Tup X,
      (if Nat.Coprime (aval a) (aval b) then
        sig (update τ p ((u + v) / 2)) (aval a) *
          (starRingEnd ℂ) (sig (update τ p ((u + v) / 2)) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0) =
      ((if Nat.Coprime (aval a) (aval b) then
          sig (update τ p u) (aval a) * (starRingEnd ℂ) (sig (update τ p u) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0) +
        (if Nat.Coprime (aval a) (aval b) then
          sig (update τ p v) (aval a) * (starRingEnd ℂ) (sig (update τ p v) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0)) / 2 := by
    intro a b
    split_ifs with h
    · exact term_mid τ p _ _ h _ u v
    · ring
  have hsum : ∀ f g : Tup X → Tup X → ℂ,
      ∑ a : Tup X, ∑ b : Tup X, (f a b + g a b) / 2 =
        ((∑ a : Tup X, ∑ b : Tup X, f a b) + ∑ a : Tup X, ∑ b : Tup X, g a b) / 2 := by
    intro f g
    simp only [Finset.sum_div, Finset.sum_add_distrib, add_div]
  unfold copSum
  simp only [key]
  rw [hsum]
  ring

/-- L7: induction over a finite set of coordinates, for any `F` with the midpoint identity. -/
theorem mid_induct (F : (ℕ → ℂ) → ℂ)
    (hF : ∀ (τ : ℕ → ℂ) (p : ℕ) (u v : ℂ),
      F (update τ p ((u + v) / 2)) = (F (update τ p u) + F (update τ p v)) / 2)
    (S : Finset ℕ) :
    ∀ τ : ℕ → ℂ, (∀ p ∈ S, ‖τ p‖ ≤ 1) →
      ∃ σ : ℕ → ℂ, (∀ p ∈ S, ‖σ p‖ = 1) ∧ (∀ p, p ∉ S → σ p = τ p) ∧ ‖F τ‖ ≤ ‖F σ‖ := by
  induction S using Finset.induction_on with
  | empty =>
    intro τ _
    exact ⟨τ, fun p hp => absurd hp (Finset.notMem_empty p), fun _ _ => rfl, le_rfl⟩
  | insert p S hpS ih =>
    intro τ hτ
    obtain ⟨u, v, hu, hv, huv⟩ := disc_mid (τ p) (hτ p (Finset.mem_insert_self p S))
    have hmid : F τ = (F (update τ p u) + F (update τ p v)) / 2 := by
      have h := hF τ p u v
      rwa [← huv, update_eq_self] at h
    have step : ∀ w : ℂ, ‖w‖ = 1 → ‖F τ‖ ≤ ‖F (update τ p w)‖ →
        ∃ σ : ℕ → ℂ, (∀ q ∈ insert p S, ‖σ q‖ = 1) ∧ (∀ q, q ∉ insert p S → σ q = τ q) ∧
          ‖F τ‖ ≤ ‖F σ‖ := by
      intro w hw hle
      have hτ' : ∀ q ∈ S, ‖update τ p w q‖ ≤ 1 := by
        intro q hq
        have hqp : q ≠ p := fun e => hpS (e ▸ hq)
        rw [update_of_ne hqp]
        exact hτ q (Finset.mem_insert_of_mem hq)
      obtain ⟨σ, hσ1, hσ2, hσ3⟩ := ih (update τ p w) hτ'
      refine ⟨σ, ?_, ?_, le_trans hle hσ3⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with h | h
        · rw [h, hσ2 p hpS, update_self]
          exact hw
        · exact hσ1 q h
      · intro q hq
        have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
        have hqp : q ≠ p := fun e => hq (e ▸ Finset.mem_insert_self p S)
        rw [hσ2 q hqS, update_of_ne hqp]
    rcases norm_le_of_mid hmid with h | h
    · exact step u hu h
    · exact step v hv h

/-- L8: the finite set of primes dividing some `aval a`. -/
def S0 (X : Data) : Finset ℕ := Finset.univ.biUnion (fun a : Tup X => (aval a).primeFactors)

/-- L8: `sig τ n` reads `τ` only on `n.primeFactors`. -/
theorem sig_congr {τ τ' : ℕ → ℂ} {n : ℕ} (h : ∀ q ∈ n.primeFactors, τ q = τ' q) :
    sig τ n = sig τ' n :=
  Finset.prod_congr rfl h

/-- L8: `copSum` reads `τ` only on `S0 X`. -/
theorem copSum_congr (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ)
    {τ τ' : ℕ → ℂ} (h : ∀ q ∈ S0 X, τ q = τ' q) :
    copSum X k L A0 ν M N τ α β = copSum X k L A0 ν M N τ' α β := by
  have hs : ∀ a : Tup X, sig τ (aval a) = sig τ' (aval a) := fun a =>
    sig_congr (fun q hq => h q (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hq⟩))
  unfold copSum
  simp only [hs]

/-- L9: `EngineHeadPlan.Avg` (the paper line 902). -/
theorem main : EngineHeadPlan.Avg := by
  intro X k L A0 ν M N ξ α β hξ
  obtain ⟨σ0, hσ1, -, hσ3⟩ := mid_induct (fun τ => copSum X k L A0 ν M N τ α β)
    (fun τ p u v => copSum_mid X k L A0 ν M N α β τ p u v) (S0 X) ξ (fun p _ => hξ p)
  refine ⟨fun p => if p ∈ S0 X then σ0 p else 1, ?_, ?_⟩
  · intro p
    dsimp only
    split_ifs with hp
    · exact hσ1 p hp
    · exact norm_one
  · have hc : copSum X k L A0 ν M N σ0 α β =
        copSum X k L A0 ν M N (fun p => if p ∈ S0 X then σ0 p else 1) α β :=
      copSum_congr X k L A0 ν M N α β (fun q hq => by simp only [hq, ↓reduceIte])
    rw [← hc]
    exact hσ3

end AvgP637

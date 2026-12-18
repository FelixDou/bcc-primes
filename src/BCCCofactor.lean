import R2
import ThmCofDefs
import BDataConstruction
import Moduli2PrimePairs1524

/-!
# Masked cofactor comparison for BCC primes
This file adapts the band bridge in Scott D. Hughes, OwnerModuliHyps.lean,
and the parameter choices in Moduli2PrimePairs1524.lean, v1.0.0 (2026).
It adds arbitrary masks on both sets of primes, keeps the sign of the
comparison, and bounds the proper powers after restriction.
Upstream files copyright 2026 Scott D. Hughes. Apache License 2.0.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace BCC.Cofactor
open Finset Filter ModuliPlan Moduli2Aux1517 Moduli2Sum1522
open scoped Classical
open OMA.R_arxiv_2401_00270_R2

@[reducible] noncomputable def data {K : ℕ} (v : Fin K → ℝ) : Dirty.Data :=
  ⟨K, 0, fun i => Moduli.band 2 (v i), v, 0, BNonVacProof.onePosition,
    BNonVacProof.oneCompanion⟩

lemma mem_P {K : ℕ} (v : Fin K → ℝ) (i : Fin K) (p : ℕ) :
    p ∈ Dirty.P (data v) i ↔ p ∈ Moduli.band 2 (v i) := by
  unfold Dirty.P data Moduli.band
  simp only [Finset.mem_filter]
  tauto

noncomputable def mask (S : ℕ → Prop) [DecidablePred S] (q : ℕ) : ℂ :=
  if S q then 1 else 0

lemma mask_sig {K : ℕ} {c : ℝ} {v : Fin K → ℝ} (S : ℕ → Prop) [DecidablePred S]
    (u : Tuples K c v) :
    EngineEnd.sig (mask S) (tupleProd u) =
    if ∀ i, S (u i).val then (1 : ℂ) else 0 := by
  have hp : ∀ i, (u i).val.Prime := fun i => (mem_filter.mp (u i).property).2.1
  unfold EngineEnd.sig
  split_ifs with hu
  · apply prod_eq_one
    intro q hq
    obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨i, _, hi⟩ := (hq'.prime.dvd_finsetProd_iff (fun i => (u i).val)).mp hd
    rw [(Nat.prime_dvd_prime_iff_eq hq' (hp i)).mp hi]
    exact ite_eq_left (hu i)
  · push Not at hu
    obtain ⟨i, hi⟩ := hu
    have hh : (u i).val ∈ (tupleProd u).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp i, dvd_prod_of_mem (fun j => (u j).val) (mem_univ i),
        (tupleProd_pos u).ne'⟩
    exact prod_eq_zero hh (ite_eq_right hi)

lemma masked_re {K : ℕ} (v : Fin K → ℝ) (S : ℕ → Prop) [DecidablePred S]
    (G : ℕ → ℝ) (x : ℝ) (H : Finset ℕ) :
    (∑ h ∈ H, -(ThmCof.Sh (data v) (EngineEnd.sig (mask S))
       (fun n => (G n : ℂ)) 2 x h).re) =
    ∑ u : Tuples K 2 v, if ∀ i, S (u i).val then
      inner H (tupleProd u) (fun n => -G n) 2 x else 0 := by
  let e : ((i : Fin (data v).K) → {p : ℕ // p ∈ Dirty.P (data v) i}) ≃
      Tuples K 2 v :=
    Equiv.piCongrRight fun i => Equiv.subtypeEquivRight (mem_P v i)
  simp only [ThmCof.Sh, Complex.re_sum, ← sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  have hav : TypeI.av a = tupleProd (e a) := rfl
  simp only [hav, mask_sig S, Moduli2Sum1522.inner, Finset.sum_filter, apply_ite Complex.re,
    Complex.zero_re]
  by_cases hu : ∀ i, S (e a i).val
  · simp only [ite_eq_left hu, one_mul, Complex.ofReal_re]
    apply sum_congr rfl
    intro h _
    split_ifs <;> simp
  · simp [hu]

noncomputable def primeLog (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

noncomputable def excess (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - primeLog n

lemma excess_nonneg (n : ℕ) : 0 ≤ excess n := by
  by_cases hp : n.Prime
  · simp [excess, primeLog, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [excess, primeLog, hp]

lemma excess_le {n : ℕ} {X : ℝ} (hn : 0 < n) (h : (n : ℝ) ≤ X) :
    excess n ≤ if n ∈ ModuliAux.properPrimePowers ⌊X⌋₊ then Real.log X else 0 := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (le_trans (by exact_mod_cast hn : (1:ℝ) ≤ n) h)
  by_cases hp : n.Prime
  · rw [excess, primeLog, ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
    split_ifs <;> first | exact hlog | exact le_rfl
  rw [excess, primeLog, ite_eq_right hp, sub_zero]
  split_ifs with hpp
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hn) h)
  · have hz : ArithmeticFunction.vonMangoldt n = 0 := by
      by_contra hne
      exact hpp (properPrimePower_of_vonMangoldt_ne_zero (Nat.le_floor h) hp hne)
    exact hz.le

lemma excess_bound {K : ℕ} (v : Fin K → ℝ) (H : Finset ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ u : Tuples K 2 v, inner H (tupleProd u) excess 2 x) ≤
    Real.log (2*x) * (Real.exp (2 * ∑ i, v i) *
      (Real.sqrt (2*x) * Real.log (2*x) / Real.log 2)) := by
  let a := tupleProd (b := fun i => Moduli.band 2 (v i))
  rw [sum_inner_eq_sum_pairs a]
  calc
    _ ≤ ∑ z ∈ pairs a H x, if a z.1 * z.2 - 2 ∈ ModuliAux.properPrimePowers ⌊2*x⌋₊ then
            Real.log (2*x) else 0 :=
        sum_le_sum fun z hz => excess_le (pair_bounds hz).1 (pair_bounds hz).2
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (card_proper_pairs_bound K 2 v H hx)
        (Real.log_nonneg (by linarith))




/-- Removing any of the tuples can only decrease their total excess. -/
lemma combine {K : ℕ} (v : Fin K → ℝ) (H : Finset ℕ)
    (S : ℕ → Prop) [DecidablePred S] (M : ℕ → ℝ) (x : ℝ) :
    (∑ u : Tuples K 2 v, if ∀ i, S (u i).val then
      inner H (tupleProd u) (fun n => M n - primeLog n) 2 x else 0) ≤
    (∑ h ∈ H, ‖ThmCof.Sh (data v) (EngineEnd.sig (mask S))
      (fun n => ((ArithmeticFunction.vonMangoldt n - M n : ℝ) : ℂ)) 2 x h‖) +
    ∑ u : Tuples K 2 v, inner H (tupleProd u) excess 2 x := by
  let G := fun n : ℕ => ArithmeticFunction.vonMangoldt n - M n
  have hn (h : ℕ) (_ : h ∈ H) :
      -(ThmCof.Sh (data v) (EngineEnd.sig (mask S)) (fun n => (G n : ℂ)) 2 x h).re ≤
        ‖ThmCof.Sh (data v) (EngineEnd.sig (mask S)) (fun n => (G n : ℂ)) 2 x h‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum hn) le_rfl)
  rw [masked_re v S G x H, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  by_cases hu : ∀ i, S (u i).val
  · rw [ite_eq_left hu, ite_eq_left hu]
    unfold Moduli2Sum1522.inner
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro h _
    dsimp only [G, excess]
    exact le_of_eq (by ring)
  · rw [ite_eq_right hu, ite_eq_right hu, zero_add]
    exact sum_nonneg fun _ _ => excess_nonneg _

lemma inner_eq (T : ℕ → Prop) [DecidablePred T] (H : Finset ℕ) (a : ℕ)
    (G : ℕ → ℝ) (x : ℝ) :
    inner (H.filter fun h => h.Prime ∧ T h) a G 2 x =
    ∑ h ∈ H.filter (fun h => h.Prime ∧ T h ∧ x < ((((a*h : ℕ) : ℤ)-2 : ℤ) : ℝ) ∧
      ((((a*h : ℕ) : ℤ)-2 : ℤ) : ℝ) ≤ 2*x), G (((a*h : ℕ) : ℤ)-2).toNat := by
  apply Finset.sum_congr _ fun _ _ => rfl
  ext h
  simp only [mem_filter, and_assoc]

lemma k_one : k 1 = (1/10 : ℝ) := by norm_num [k]

theorem h1 (hh : ThmCof.Std2Body) : H1 := by
  obtain ⟨B, hB⟩ := hh 2 (by norm_num)
  have hk0 := ModuliAuxScale.k_pos (by norm_num : (0:ℝ) < 1)
  have hk1 := ModuliAuxScale.k_le_tenth 1
  obtain ⟨K, hK, hk⟩ := hB 2 (k 1) (1/4) le_rfl
    (by norm_num) (by norm_num) hk0 (by linarith) (by linarith)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hK
  obtain ⟨C, x0, hC⟩ := hk 2 (by norm_num)
  refine ⟨N, B, C+1, ?_⟩
  filter_upwards [eventually_ge_atTop x0, ModuliAuxScale.eventually_parameters N
    (by norm_num : (0:ℝ) < 1) B 2, eventually_ge_atTop (1:ℝ),
    Moduli2PrimePairs1524.proper_loss_small N 1] with x hx hpar hx1 hloss
  intro S T sD tD
  let J := Icc 1 (⌊2*x⌋₊ + 2)
  let H := J.filter (fun h => h.Prime ∧ T h)
  let v := w N 1 x
  let M := Moduli.Lw (W B x)
  let f (h : ℕ) := ‖ThmCof.Sh (data v) (EngineEnd.sig (mask S))
        (fun n => ((ArithmeticFunction.vonMangoldt n - M n : ℝ) : ℂ)) 2 x h‖
  have hsum : (∑ h ∈ H, f h) ≤ C*x / Real.log x ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => norm_nonneg _)).trans ?_
    have hmask (p : ℕ) : ‖mask S p‖ ≤ 1 := by
      unfold mask
      split_ifs <;> simp
    have h := hC x hx (data v) rfl (mask S) (W B x)
      ⟨fun _ => rfl, ModuliAuxScale.witness N 1 x, hpar.1⟩ hmask hpar.2.1 hpar.2.2.1
    rw [Real.rpow_neg (Real.log_nonneg hx1), Real.rpow_two, ← div_eq_mul_inv] at h
    exact h
  have htotal := (combine v H S M x).trans
    (add_le_add hsum ((excess_bound v H hx1).trans hloss))
  rw [← add_div, show C*x + x = (C+1)*x by ring] at htotal
  dsimp only
  have hw : v = fun i : Fin (N+1) => Real.log x ^ (1/10:ℝ) * (16:ℝ)^i.val := by
    funext i
    simp only [v, w, k_one]
  simp only [H, J, inner_eq, primeLog] at htotal
  rw [hw] at htotal
  exact htotal

end BCC.Cofactor


import H613Setup
import H613VMain
import H613Scales
namespace HeadV613
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd Finset
set_option maxHeartbeats 800000

lemma data_vb (t : ℕ) (ht : 10^30 ≤ t) (i : Fin (data t).K) :
    (1 : ℝ)/32 ≤ Vb (data t) i := by
  have hp : P (data t) i = exactBand 2 (vw t i) := by
    ext p
    simp [P,data,bandData,exactBand,and_assoc]
    tauto
  rw [Vb,hp]
  exact HeadBand613.v1_explicit 2 (by norm_num) (vw t i) (vw_lower t ht i)

lemma data_band_lower (t : ℕ) (i : Fin (data t).K) (p : ℕ) (hp : p ∈ P (data t) i) :
    Real.exp (vw t i) < (p : ℝ) := by
  exact (mem_filter.mp (mem_filter.mp hp).1).2.2

lemma vw_order (t : ℕ) (i j : Fin 21) (hij : i < j) : 2*vw t i ≤ vw t j := by
  have hp : (16 : ℕ)^(i.val+1) ≤ 16^j.val := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2*ve t i ≤ ve t j := by
    dsimp [ve]
    have hm := Nat.mul_le_mul_left (t^2+22) hp
    rw [pow_succ (16 : ℕ) i.val] at hm
    calc
      2*((t^2+22)*16^i.val) ≤ 16*((t^2+22)*16^i.val) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)
      _ = (t^2+22)*(16^i.val*16) := by ring
      _ ≤ (t^2+22)*16^j.val := hm
  have her : (2 : ℝ)*(ve t i : ℝ) ≤ ve t j := by exact_mod_cast he
  have hm := mul_le_mul_of_nonneg_right her (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  simpa only [vw,mul_assoc] using hm

lemma data_distinct (t : ℕ) (i j : Fin (data t).K) (hij : i ≠ j)
    (p q : ℕ) (hp : p ∈ P (data t) i) (hq : q ∈ P (data t) j) : p ≠ q := by
  intro he
  subst q
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := data_band_upper t i p hp
    have h2 := data_band_lower t j p hq
    have h3 := Real.exp_le_exp.mpr (vw_order t i j hlt)
    exact (not_lt_of_ge (h1.trans h3)) h2
  · have h1 := data_band_upper t j p hq
    have h2 := data_band_lower t i p hp
    have h3 := Real.exp_le_exp.mpr (vw_order t j i hgt)
    exact (not_lt_of_ge (h1.trans h3)) h2

lemma pair_coprime (t : ℕ) (F : ListPair (data t)) : F.ap.Coprime F.bp := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply Nat.coprime_prod_right_iff.mpr
  intro j _
  apply (Nat.coprime_primes (mem_filter.mp (F.a i).property).2
    (mem_filter.mp (F.b j).property).2).mpr
  by_cases hij : i = j
  · subst j
    exact fun he => F.different i (Subtype.ext he)
  · exact data_distinct t i j hij _ _ (F.a i).property (F.b j).property

lemma ListPair.ap_odd {X : Data} (F : ListPair X)
    (hbase : ∀ i, 2 < (F.a i).val) : Odd F.ap := by
  unfold ListPair.ap
  apply Finset.prod_induction
  · exact fun _ _ ha hb => ha.mul hb
  · exact ⟨0, by norm_num⟩
  · intro i _
    exact ((Finset.mem_filter.mp (F.a i).property).2.odd_of_ne_two (by have := hbase i; omega))

lemma odd_ratio (a b : ℕ) (ha : Odd a) (hab : a ≤ 2*b) : a < 2*b := by
  rcases ha with ⟨k,hk⟩
  omega

lemma eta_pins : eta 1 = 0 ∧ eta 2 = 1 ∧ eta 4 = 0 := by
  refine ⟨?_,?_,?_⟩
  · apply etaB.zero_of_le_dist; norm_num [etaB,Real.dist_eq]
  · apply etaB.one_of_mem_closedBall; norm_num [etaB,Metric.mem_closedBall,Real.dist_eq]
  · apply etaB.zero_of_le_dist; norm_num [etaB,Real.dist_eq]

lemma psi_pins : psi 0 = 1 ∧ psi 4 = 1 ∧ psi 5 = 0 := by
  refine ⟨psi_one 0 (by norm_num),psi_one 4 (by norm_num),?_⟩
  apply psiB.zero_of_le_dist
  norm_num [psiB,Real.dist_eq]
end HeadV613

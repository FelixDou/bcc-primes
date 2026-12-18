import Pair641Defs

namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

lemma int_nat_Icc (T : ℝ) (hT : 0 ≤ T) :
    Finset.Icc (1 : ℤ) ⌊T⌋ = (Finset.Icc (1 : ℕ) ⌊T⌋₊).map
      ⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩ := by
  ext z
  simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
  rw [← Int.natCast_floor_eq_floor hT]
  constructor
  · intro h
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
    omega
  · rintro ⟨n, hn, rfl⟩
    exact_mod_cast hn

lemma box_cast_sum (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (F : ℤ → ℤ → ℤ → ℤ → ℝ) :
  (∑ m ∈ Finset.Icc (1:ℤ) ⌊2*M⌋,
    ∑ kk ∈ Finset.Icc (1:ℤ) ⌊2*N⌋,
    ∑ r ∈ Finset.Icc (1:ℤ) ⌊2*M⌋,
    ∑ s ∈ Finset.Icc (1:ℤ) ⌊2*N⌋, F m kk r s) =
  ∑ q ∈ Bbox M N, F (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ) := by
  rw [int_nat_Icc (2*M) (by positivity), int_nat_Icc (2*N) (by positivity)]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Bbox, Pbox, A,
    Finset.product_eq_sprod]
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]

lemma wt_nonneg (α β : ℤ → ℂ) (q : PairPos) : 0 ≤ wt α β q := by
  unfold wt
  positivity

lemma wt_le (Sa Sb : ℝ) (α β : ℤ → ℂ)
    (hα : ∀ z, ‖α z‖ ≤ Sa) (hβ : ∀ z, ‖β z‖ ≤ Sb) (q : PairPos) :
    wt α β q ≤ (Sa*Sb)^2 := by
  have ha : 0 ≤ Sa := (norm_nonneg _).trans (hα 0)
  have hb : 0 ≤ Sb := (norm_nonneg _).trans (hβ 0)
  calc
    _ ≤ Sa * Sa * Sb * Sb := by
      exact mul_le_mul (mul_le_mul (mul_le_mul (hα _) (hα _) (norm_nonneg _) ha)
        (hβ _) (norm_nonneg _) (by positivity)) (hβ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma nu_one (ν : ℤ) (hν : ν ≠ 0) : 1 ≤ |(ν : ℝ)| := by
  have h : 1 ≤ ν.natAbs := Int.natAbs_pos.mpr hν
  have hh : (1 : ℤ) ≤ |ν| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  exact_mod_cast hh

lemma pair_products (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (p : ℕ × ℕ) (hp : p ∈ Pbox M N) :
    1 ≤ p.1 * p.2 ∧ (p.1 * p.2 : ℕ) ≤ ⌊4*(M*N)⌋₊ ∧
    ((p.1*p.2 : ℕ) : ℝ) ≤ 4*(M*N) := by
  rcases Finset.mem_product.mp hp with ⟨hm,hk⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm0,hm1⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk0,hk1⟩
  have hm2 : (p.1 : ℝ) ≤ 2*M := (Nat.le_floor_iff (by positivity)).mp hm1
  have hk2 : (p.2 : ℝ) ≤ 2*N := (Nat.le_floor_iff (by positivity)).mp hk1
  have hb : ((p.1*p.2 : ℕ) : ℝ) ≤ 4*(M*N) := by
    push_cast
    nlinarith [mul_le_mul hm2 hk2 (Nat.cast_nonneg p.2) (by positivity : 0 ≤ 2*M)]
  exact ⟨Nat.mul_pos hm0 hk0, (Nat.le_floor_iff (by positivity)).mpr hb, hb⟩

lemma CF_le_tau (M N : ℝ) (n : ℕ) : ((CF M N n).card:ℝ) ≤ tau n := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp,he⟩
    rcases Finset.mem_product.mp hp with ⟨hm,hk⟩
    have hm0 := (Finset.mem_Icc.mp hm).1
    have hk0 := (Finset.mem_Icc.mp hk).1
    exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, by nlinarith⟩
  · intro p hp q hq heq
    have ep := (Finset.mem_filter.mp hp).2
    have eq := (Finset.mem_filter.mp hq).2
    have hp0 := (Finset.mem_Icc.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hp).1).1).1
    apply Prod.ext heq
    apply Nat.eq_of_mul_eq_mul_left hp0
    simpa only [heq] using ep.trans eq.symm

lemma RF_le_tau (M N : ℝ) (ν : ℤ) (l h : ℕ) :
    ((RF M N ν l h).card:ℝ) ≤ tau (((l:ℤ)*(h:ℤ)-ν).toNat) := by
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (CF_le_tau M N _)
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp,he⟩
  apply Finset.mem_filter.mpr ⟨hp, ?_⟩
  rw [← he, Int.toNat_natCast]

lemma weighted_indicator_le {ι : Type*} (s : Finset ι) (P : ι → Prop)
    (w : ι → ℝ) (C : ℝ) (hw : ∀ q ∈ s, w q ≤ C) :
    (∑ q ∈ s, w q * (if P q then 1 else 0)) ≤ C * (s.filter P).card := by
  calc
    _ = ∑ q ∈ s.filter P, w q := by simp [Finset.sum_filter]
    _ ≤ ∑ _q ∈ s.filter P, C := Finset.sum_le_sum fun q hq => hw q (Finset.mem_filter.mp hq).1
    _ = _ := by simp [mul_comm]

end PairBound641

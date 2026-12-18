import ReduceDraft951

noncomputable section
open Finset
namespace ReduceProbe951

/-- A tuple can be recovered prime by prime from its product in disjoint bands. -/
theorem tuple_product_injective (X : Dirty.Data)
    (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) :
    Function.Injective (@TypeI.av X) := by
  classical
  intro a b hab
  funext i
  apply Subtype.ext
  have hai : (a i).val.Prime := (Finset.mem_filter.mp (a i).property).2
  have hadvd : (a i).val ∣ TypeI.av a := Finset.dvd_prod_of_mem _ (mem_univ i)
  rw [hab] at hadvd
  obtain ⟨j, _, hj⟩ := (hai.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hadvd
  have hbj : (b j).val.Prime := (Finset.mem_filter.mp (b j).property).2
  have hp : (a i).val = (b j).val := (Nat.prime_dvd_prime_iff_eq hai hbj).mp hj
  have hij : i = j := by
    by_contra hne
    have hd := Finset.disjoint_left.mp (hdis i j hne)
    have hm : (a i).val ∈ Dirty.P X j := hp ▸ (b j).property
    exact hd (a i).property hm
  subst j
  exact hp

theorem fb_divisor_bound : FbDivisorBound := by
  classical
  intro X ξ γ N hdis hξ hγ hN
  let S := (Finset.univ : Finset ((i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i})).filter
    (fun a => TypeI.av a ∣ N)
  have hnorm : ‖TypeI.Fb X ξ γ N‖ ≤ (S.card : ℝ) := by
    unfold TypeI.Fb
    rw [← Finset.sum_filter]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ a ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro a _
        rw [norm_mul]
        exact (mul_le_mul (hξ _) (hγ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _ = (S.card : ℝ) := by simp
  have hcard : S.card ≤ N.divisors.card := by
    apply Finset.card_le_card_of_injOn (@TypeI.av X)
    · intro a ha
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2, by omega⟩
    · exact (tuple_product_injective X hdis).injOn
  exact hnorm.trans (by exact_mod_cast hcard)

end ReduceProbe951

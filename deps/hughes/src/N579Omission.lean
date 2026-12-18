import EndNonvac565
namespace EndV579
open Reg Count Dirty Engine EngineRoot Finset

/-- Bounding the full list avoids needing to count the survivors of an omission. -/
lemma list_upper {X : Data} (e : Fin X.K → ℕ)
    (hb : ∀ q : Site X, val q ≤ 2 ^ (2 * e q.1))
    (G : Finset (Site X)) (hG : IsG (setup X) G) :
    (∏ q ∈ G, val q) ≤ 2 ^ (2 * (X.J + 1) * ∑ i, e i) := by
  classical
  have hcount (i : Fin X.K) : (G.filter (fun q => q.1 = i)).card = X.J + 1 := hG i
  calc
    (∏ q ∈ G, val q) = ∏ i : Fin X.K, ∏ q ∈ G with q.1 = i, val q :=
      (Finset.prod_fiberwise G (fun q : Site X => q.1) val).symm
    _ ≤ ∏ i : Fin X.K, (2 ^ (2 * e i)) ^ (X.J + 1) := by
      apply Finset.prod_le_prod
      intro i _
      calc
        _ ≤ ∏ _q ∈ G with _q.1 = i, 2 ^ (2 * e i) := by
          apply Finset.prod_le_prod
          intro q hq
          have hi := (Finset.mem_filter.mp hq).2
          simpa only [hi] using hb q
        _ = _ := by rw [Finset.prod_const, hcount]
    _ = 2 ^ (2 * (X.J + 1) * ∑ i, e i) := by
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

lemma omission_upper {X : Data} (e : Fin X.K → ℕ)
    (hb : ∀ q : Site X, val q ≤ 2 ^ (2 * e q.1))
    (G : Finset (Site X)) (hG : IsG (setup X) G)
    (Dd : ℕ) (hD : IsOmission X G Dd) :
    Dd < 2 ^ (2 * (X.J + 1) * ∑ i, e i + 1) := by
  classical
  obtain ⟨o, _, rfl⟩ := hD
  have hsub : (∏ q ∈ G \ Finset.univ.image o, val q) ≤ ∏ q ∈ G, val q := by
    apply Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset
    intro q _ _
    exact (Finset.mem_filter.mp q.2.property).2.one_lt.le
  apply lt_of_le_of_lt (hsub.trans (list_upper e hb G hG))
  rw [pow_succ]
  have : 0 < (2 : ℕ) ^ (2 * (X.J + 1) * ∑ i, e i) := by positivity
  omega
end EndV579

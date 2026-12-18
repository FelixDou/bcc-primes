import RegChain

/-!
# Proof of `Reg.Split` (n19, eq:split, the paper line 711).

At an entry `(x, y)` with `AAA(s,t) ≠ 0` the states are joined, so `band` restricted to
`G_s \ G_t` (and to `G_t \ G_s`) is a bijection onto `Fin K`. Each factor `kd` is `Q + P`
(`kd a b = Qvac a b + ov * ov`), and expanding the product over a set on which `band` is a
bijection onto `Fin K` gives the sum over `I : Finset (Fin K)` (`prod_add_band`).
-/

namespace Reg

open Matrix Finset

/-- Expanding `∏ (f + g)` over a set meeting every band exactly once, indexed by subsets of bands. -/
theorem prod_add_band {S : Type} [DecidableEq S] {K : ℕ} (band : S → Fin K) (T : Finset S)
    (hT : ∀ i : Fin K, (T.filter (fun p => band p = i)).card = 1) (f g : S → ℂ) :
    ∏ p ∈ T, (f p + g p) = ∑ I : Finset (Fin K), ∏ p ∈ T, (if band p ∈ I then f p else g p) := by
  have hinj : ∀ p ∈ T, ∀ q ∈ T, band p = band q → p = q := by
    intro p hp q hq hpq
    exact Finset.card_le_one.mp (hT (band q)).le p (by simp [hp, hpq]) q (by simp [hq])
  have hsurj : ∀ i : Fin K, ∃ p ∈ T, band p = i := by
    intro i
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hT i]; norm_num)
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have key : ∀ U ∈ T.powerset, T.filter (fun p => band p ∈ U.image band) = U := by
    intro U hU
    have hU' : U ⊆ T := Finset.mem_powerset.mp hU
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, q, hq, hqp⟩
      rwa [hinj p hp q (hU' hq) hqp.symm]
    · intro hp
      exact ⟨hU' hp, p, hp, rfl⟩
  rw [Finset.prod_add]
  refine Finset.sum_nbij' (fun U => U.image band) (fun I => T.filter (fun p => band p ∈ I))
    ?_ ?_ ?_ ?_ ?_
  · intro U _
    simp
  · intro I _
    simp [Finset.filter_subset]
  · exact key
  · intro I _
    ext i
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨_, hpI⟩, rfl⟩
      exact hpI
    · intro hi
      obtain ⟨p, hp, rfl⟩ := hsurj i
      exact ⟨p, ⟨hp, hi⟩, rfl⟩
  · intro U hU
    rw [Finset.prod_ite, key U hU]
    congr 1
    apply Finset.prod_congr _ (fun _ _ => rfl)
    have hU' : U ⊆ T := Finset.mem_powerset.mp hU
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hp, hn⟩
      refine ⟨hp, ?_⟩
      rintro ⟨q, hq, hqp⟩
      exact hn (by rwa [hinj p hp q (hU' hq) hqp.symm])
    · rintro ⟨hp, hn⟩
      exact ⟨hp, fun hpU => hn ⟨p, hpU, rfl⟩⟩

/-- In a band where `G` has `J+1` sites and `G ∩ G'` has `J`, `G \ G'` has exactly one. -/
theorem card_sdiff_band {S : Type} [DecidableEq S] {K J : ℕ} (band : S → Fin K) (G G' : Finset S)
    (i : Fin K) (hG : (G.filter (fun p => band p = i)).card = J + 1)
    (hI : ((G ∩ G').filter (fun p => band p = i)).card = J) :
    ((G \ G').filter (fun p => band p = i)).card = 1 := by
  have e : (G \ G').filter (fun p => band p = i) =
      G.filter (fun p => band p = i) \ (G ∩ G').filter (fun p => band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have e2 : (G ∩ G').filter (fun p => band p = i) ∩ G.filter (fun p => band p = i) =
      (G ∩ G').filter (fun p => band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [e, Finset.card_sdiff, e2, hG, hI]
  omega

theorem kd_eq_Q_add (D : Setup) (p : D.S) (a b : D.L p) :
    kd a b = Qvac D p a b + ov D p * ov D p := by
  simp [kd, Qvac, Pvac, Matrix.sub_apply, Matrix.one_apply]

theorem split_proof : Split := by
  intro D AAA hJ
  ext x y
  simp only [Matrix.sum_apply]
  by_cases h0 : AAA x.1.1 y.1.1 = 0
  · simp [bA, ASI, h0]
  have hj := hJ _ _ h0
  have hB : ∀ i, ((grp x.1.1 \ grp y.1.1).filter (fun p => D.band p = i)).card = 1 := by
    intro i
    exact card_sdiff_band D.band _ _ i (x.1.1.2 i) (hj i)
  have hA : ∀ i, ((grp y.1.1 \ grp x.1.1).filter (fun p => D.band p = i)).card = 1 := by
    intro i
    refine card_sdiff_band D.band _ _ i (y.1.1.2 i) ?_
    rw [Finset.inter_comm]
    exact hj i
  have eB : (∏ p ∈ grp x.1.1 \ grp y.1.1, kd (D.line (pos x.1.1) p) (y.1.2 p)) =
      ∑ I : Finset (Fin D.K), ∏ p ∈ grp x.1.1 \ grp y.1.1,
        (if D.band p ∈ I then Qvac D p (D.line (pos x.1.1) p) (y.1.2 p) else ov D p * ov D p) := by
    rw [← prod_add_band D.band _ hB]
    exact Finset.prod_congr rfl (fun p _ => kd_eq_Q_add D p _ _)
  have eA : (∏ p ∈ grp y.1.1 \ grp x.1.1, kd (x.1.2 p) (D.line (pos y.1.1) p)) =
      ∑ St : Finset (Fin D.K), ∏ p ∈ grp y.1.1 \ grp x.1.1,
        (if D.band p ∈ St then Qvac D p (x.1.2 p) (D.line (pos y.1.1) p) else ov D p * ov D p) := by
    rw [← prod_add_band D.band _ hA]
    exact Finset.prod_congr rfl (fun p _ => kd_eq_Q_add D p _ _)
  show AAA x.1.1 y.1.1 * Xent D x y = _
  unfold Xent ASI
  rw [eB, eA]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun St _ => Finset.sum_congr rfl (fun I _ => ?_))
  ring

end Reg

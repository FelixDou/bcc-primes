import MvPlan
import CoefCount664

/-! Exact frozen Coef theorem, unit. Adapted from n23 in a fresh namespace. -/

namespace CoefProof664

open Finset Complex CoefCount664

theorem identity_of_mapsTo (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ)
    (hmap : ∀ x ∈ Fintype.piFinset (fun _ : Fin j => Pset), ∏ i, x i ∈ Icc 1 N) (t : ℝ) :
    (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = ArcsMV.dpoly N (coef Pset v j) t := by
  classical
  rw [pow_sum_eq, ArcsMV.dpoly]
  unfold coef
  symm
  calc ∑ n ∈ Icc 1 N, (∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n,
          ∏ i, v (x i)) * (n : ℂ) ^ ((t : ℂ) * I)
      = ∑ n ∈ Icc 1 N, ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n,
          (∏ i, v (x i)) * ((∏ i, x i : ℕ) : ℂ) ^ ((t : ℂ) * I) := by
        refine sum_congr rfl fun n _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.1 hx).2]
    _ = _ := sum_fiberwise_of_maps_to hmap _

theorem coef_frozen : ArcsMVPlan.Coef := by
  intro Pset v j N hP hv hN1 hN
  refine ⟨coef Pset v j, fun t => identity_of_mapsTo Pset v j N (fun x hx => ?_) t,
    coef_l2 Pset hP v hv j N⟩
  rw [Fintype.mem_piFinset] at hx
  rw [mem_Icc]
  refine ⟨Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (hP _ (hx i)).ne_zero), ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hN1
  · obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup Pset ⟨x ⟨0, hj⟩, hx ⟨0, hj⟩⟩ id
    calc ∏ i, x i ≤ (Pset.sup id) ^ (univ : Finset (Fin j)).card :=
          prod_le_pow_card _ _ _ fun i _ => le_sup (f := id) (hx i)
      _ = p ^ j := by rw [card_univ, Fintype.card_fin, hsup]; rfl
      _ ≤ N := hN p hp

end CoefProof664

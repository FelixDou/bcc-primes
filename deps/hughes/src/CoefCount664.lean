import MvDefs

/-! Coefficient counting. Adapted from the n23 pricing proof,
with fresh declaration names; frozen definitions imported unchanged. -/

namespace CoefCount664

open Finset Complex

/-- The coefficient of `n^{it}` in `(∑_{p ∈ Pset} v_p p^{it})^j`: the sum of `∏ v (x i)` over
tuples `x : Fin j → Pset` with product `n`. -/
noncomputable def coef (Pset : Finset ℕ) (v : ℕ → ℂ) (j n : ℕ) : ℂ :=
  ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, ∏ i, v (x i)

/-- `∏ (g i)^z = (∏ g i)^z` for natural bases (risk probe 1). -/
theorem prod_natCast_cpow {ι : Type*} (s : Finset ι) (g : ι → ℕ) (z : ℂ) :
    ∏ i ∈ s, ((g i : ℂ) ^ z) = ((∏ i ∈ s, g i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, Nat.cast_mul, natCast_mul_natCast_cpow]

theorem pow_sum_eq (Pset : Finset ℕ) (v : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    (∑ p ∈ Pset, v p * (p : ℂ) ^ z) ^ j =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin j => Pset), (∏ i, v (x i)) * ((∏ i, x i : ℕ) : ℂ) ^ z := by
  rw [← Fin.prod_const j, prod_univ_sum (fun _ : Fin j => Pset) (fun _ p => v p * (p : ℂ) ^ z)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_natCast_cpow]

/-- Coef identity: every `N ≥ (max Pset)^j`. -/
theorem pow_sum_eq_dpoly (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ)
    (hP : ∀ p ∈ Pset, p.Prime) (hN : (Pset.sup id) ^ j ≤ N) (t : ℝ) :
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
    _ = _ := by
        refine sum_fiberwise_of_maps_to (fun x hx => ?_) _
        rw [Fintype.mem_piFinset] at hx
        rw [mem_Icc]
        constructor
        · exact Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (hP _ (hx i)).ne_zero)
        · calc ∏ i, x i ≤ (Pset.sup id) ^ (univ : Finset (Fin j)).card :=
                prod_le_pow_card _ _ _ fun i _ => le_sup (f := id) (hx i)
            _ = (Pset.sup id) ^ j := by rw [card_univ, Fintype.card_fin]
            _ ≤ N := hN

theorem norm_coef_le (Pset : Finset ℕ) (v : ℕ → ℂ) (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (j n : ℕ) :
    ‖coef Pset v j n‖ ≤
      (((Fintype.piFinset fun _ : Fin j => Pset).filter (fun x => ∏ i, x i = n)).card : ℝ) := by
  unfold coef
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, ‖∏ i, v (x i)‖
      ≤ ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, (1 : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        have hx' := Fintype.mem_piFinset.1 (mem_filter.1 hx).1
        rw [norm_prod]
        exact prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hv _ (hx' i))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- Tuples of primes with the same product are permutations of one another, so a fiber has
at most `j!` elements (risk probe 2: unique factorization + `Tuple.sort`). -/
theorem fiber_card_le (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (j : ℕ) (x : Fin j → ℕ)
    (hx : x ∈ Fintype.piFinset fun _ : Fin j => Pset) :
    ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = ∏ i, x i)).card
      ≤ j.factorial := by
  classical
  have key : (Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = ∏ i, x i) ⊆
      (univ : Finset (Equiv.Perm (Fin j))).image (fun σ : Equiv.Perm (Fin j) => x ∘ ⇑σ) := by
    intro y hy
    rw [mem_filter, Fintype.mem_piFinset] at hy
    rw [Fintype.mem_piFinset] at hx
    have hxp : ∀ p ∈ List.ofFn x, p.Prime := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact hP _ (hx i)
    have hyp : ∀ p ∈ List.ofFn y, p.Prime := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact hP _ (hy.1 i)
    have h1 := Nat.primeFactorsList_unique (Fin.prod_ofFn x) hxp
    have h2 := Nat.primeFactorsList_unique ((Fin.prod_ofFn y).trans hy.2) hyp
    have hperm : List.Perm (List.ofFn y) (List.ofFn x) := h2.trans h1.symm
    have hs : y ∘ Tuple.sort y = x ∘ Tuple.sort x :=
      List.ofFn_injective <|
        (((Tuple.sort y).ofFn_comp_perm y).trans
          (hperm.trans ((Tuple.sort x).ofFn_comp_perm x).symm)).eq_of_pairwise'
          (Tuple.monotone_sort y).sortedLE_ofFn.pairwise
          (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
    rw [mem_image]
    refine ⟨Tuple.sort x * (Tuple.sort y)⁻¹, mem_univ _, ?_⟩
    funext i
    have h := congrFun hs ((Tuple.sort y)⁻¹ i)
    have hi : (Tuple.sort y) ((Tuple.sort y)⁻¹ i) = i := by
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, hi] at h
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    exact h.symm
  calc _ ≤ ((univ : Finset (Equiv.Perm (Fin j))).image
          (fun σ : Equiv.Perm (Fin j) => x ∘ ⇑σ)).card := card_le_card key
    _ ≤ (univ : Finset (Equiv.Perm (Fin j))).card := card_image_le
    _ = j.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

theorem fiber_card_le' (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (j n : ℕ) :
    ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = n)).card
      ≤ j.factorial := by
  classical
  by_cases h : ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = n)).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hxn := (mem_filter.1 hx).2
    have := fiber_card_le Pset hP j x (mem_filter.1 hx).1
    rw [hxn] at this
    exact this
  · rw [not_nonempty_iff_eq_empty.1 h, card_empty]; exact Nat.zero_le _

/-- Coef bound, for every `N`. -/
theorem coef_l2 (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (v : ℕ → ℂ)
    (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (j N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖coef Pset v j n‖ ^ 2 ≤ (j.factorial : ℝ) * (Pset.card : ℝ) ^ j := by
  classical
  have hr : ∀ n, (((Fintype.piFinset fun _ : Fin j => Pset).filter
      (fun y => ∏ i, y i = n)).card : ℝ) ≤ j.factorial := fun n => by
    exact_mod_cast fiber_card_le' Pset hP j n
  calc ∑ n ∈ Icc 1 N, ‖coef Pset v j n‖ ^ 2
      ≤ ∑ n ∈ Icc 1 N, (((Fintype.piFinset fun _ : Fin j => Pset).filter
          (fun y => ∏ i, y i = n)).card : ℝ) * (j.factorial : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        have h1 := norm_coef_le Pset v hv j n
        have h0 := norm_nonneg (coef Pset v j n)
        rw [sq]
        exact (mul_le_mul h1 h1 h0 (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hr n) (Nat.cast_nonneg _))
    _ = (j.factorial : ℝ) * ((((Fintype.piFinset fun _ : Fin j => Pset).filter
          (fun y => ∏ i, y i ∈ Icc 1 N)).card : ℕ) : ℝ) := by
        rw [← sum_mul, mul_comm, ← sum_card_fiberwise_eq_card_filter
          (Fintype.piFinset fun _ : Fin j => Pset) (Icc 1 N) (fun y => ∏ i, y i), Nat.cast_sum]
    _ ≤ (j.factorial : ℝ) * (((Fintype.piFinset fun _ : Fin j => Pset).card : ℕ) : ℝ) := by
        gcongr
        exact filter_subset _ _
    _ = (j.factorial : ℝ) * (Pset.card : ℝ) ^ j := by
        rw [Fintype.card_piFinset_const]; push_cast; ring

/-- Coef in one statement (the issue's Question 1 form). -/
theorem Coef_probe (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (v : ℕ → ℂ)
    (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (j : ℕ) :
    ∃ c : ℕ → ℂ, (∀ N : ℕ, (Pset.sup id) ^ j ≤ N → ∀ t : ℝ,
        (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = ArcsMV.dpoly N c t) ∧
      ∀ N : ℕ, ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 ≤ (j.factorial : ℝ) * (Pset.card : ℝ) ^ j :=
  ⟨coef Pset v j, fun N hN t => pow_sum_eq_dpoly Pset v j N hP hN t,
    fun N => coef_l2 Pset hP v hv j N⟩

end CoefCount664


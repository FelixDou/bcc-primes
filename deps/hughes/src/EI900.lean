import TypeIPlan

namespace ErrorId900

open Classical Finset TypeI TypeIPlan Dirty
noncomputable section

def H (s : Finset ℕ) (a : ℕ → ℂ) (ν : ℤ) (y : ℕ)
    (χ : DirichletCharacter ℂ y) : ℂ :=
  (starRingEnd ℂ) (χ (ν : ZMod y)) *
    ∑ N ∈ s, a N * χ (N : ZMod y)

def P (s : Finset ℕ) (a : ℕ → ℂ) (ν : ℤ) (r y : ℕ) : ℂ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
      (fun ψ => ψ.IsPrimitive),
    (starRingEnd ℂ) (ψ (ν : ZMod r)) *
      ∑ N ∈ s, if Nat.Coprime y N then a N * ψ (N : ZMod r) else 0

def B (s : Finset ℕ) (a : ℕ → ℂ) (Q : ℕ) (W : ℕ → ℂ)
    (ν : ℤ) (r : ℕ) : ℂ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
      (fun ψ => ψ.IsPrimitive),
    (starRingEnd ℂ) (ψ (ν : ZMod r)) *
      ∑ N ∈ s, a N * ψ (N : ZMod r) * Vr Q W r N

lemma floor_cutoff (T : ℝ) (hT : 0 ≤ T) (j : ℕ) :
    (j ∈ range ⌊T⌋₊ ↔ ((j + 1 : ℕ) : ℝ) ≤ T) ∧
    (j ∉ range ⌊T⌋₊ ↔ T < ((j + 1 : ℕ) : ℝ)) := by
  have h : j ∈ range ⌊T⌋₊ ↔ ((j + 1 : ℕ) : ℝ) ≤ T := by
    rw [Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff hT]
  exact ⟨h, by rw [h, not_le]⟩

lemma vr_zero_of_lt (Q r N : ℕ) (W : ℕ → ℂ) (hQr : Q < r) :
    Vr Q W r N = 0 := by
  unfold Vr
  apply Finset.sum_eq_zero
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_Icc] at hy
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hy
  exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)

lemma B_zero_of_lt (s : Finset ℕ) (a : ℕ → ℂ) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (r : ℕ)
    (hr : Q < r) : B s a Q W ν r = 0 := by
  unfold B
  apply Finset.sum_eq_zero
  intro ψ _
  rw [Finset.sum_eq_zero (fun N _ => by rw [vr_zero_of_lt Q r N W hr, mul_zero]), mul_zero]

lemma main_as_cutoff (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    TMain X Q W ν ξ γ lo hi T =
      ∑ r ∈ Icc 1 Q,
        if (r : ℝ) ≤ T then
          B (Icc lo hi) (Fb X ξ γ) Q W ν r else 0 := by
  set F : ℕ → ℂ := fun r => B (Icc lo hi) (Fb X ξ γ) Q W ν r with hFdef
  have h0 : TMain X Q W ν ξ γ lo hi T = ∑ j ∈ range ⌊T⌋₊, F (j + 1) := rfl
  have h1 : ∑ j ∈ range ⌊T⌋₊, F (j + 1) = ∑ r ∈ Icc 1 ⌊T⌋₊, F r := by
    have hI : Icc 1 ⌊T⌋₊ = Ico (0 + 1) (⌊T⌋₊ + 1) := by ext x; simp
    rw [hI, ← Finset.sum_Ico_add', Finset.range_eq_Ico]
  have h2 : ∑ r ∈ Icc 1 ⌊T⌋₊, F r = ∑ r ∈ (Icc 1 Q).filter (fun r => r ≤ ⌊T⌋₊), F r := by
    symm
    apply Finset.sum_subset
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      omega
    · intro r hr hr'
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hr hr'
      exact B_zero_of_lt _ _ _ _ _ _ (by
        by_contra hc; push Not at hc; exact absurd (hr' ⟨hr.1, hc⟩) (by omega))
  rw [h0, h1, h2, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  exact if_congr (Nat.le_floor_iff hT) rfl rfl

lemma main_difference (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    TMain X Q W ν ξ γ lo hi (Q : ℝ) -
      TMain X Q W ν ξ γ lo hi T =
      ∑ r ∈ Icc 1 Q, if T < (r : ℝ) then
        B (Icc lo hi) (Fb X ξ γ) Q W ν r else 0 := by
  rw [main_as_cutoff X Q W ν ξ γ lo hi (Q : ℝ) (Nat.cast_nonneg Q),
    main_as_cutoff X Q W ν ξ γ lo hi T hT, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrQ : (r : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hr).2
  rw [if_pos hrQ]
  by_cases h : (r : ℝ) ≤ T
  · rw [if_pos h, if_neg (not_lt.mpr h), sub_self]
  · rw [if_neg h, if_pos (not_le.mp h), sub_zero]

abbrev Fiber (y r : ℕ) := {χ : DirichletCharacter ℂ y // χ.conductor = r}
abbrev Prim (r : ℕ) := {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}

lemma fiber_value_int (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (e : Fiber (r * d) r ≃ Prim r)
    (he : ∀ χ, ∀ n : ℕ, χ.1 (n : ZMod (r * d)) =
        (e χ).1 (n : ZMod r) * if Nat.Coprime n d then 1 else 0)
    (ν : ℤ) (hν : Nat.Coprime (r * d) ν.natAbs) (χ : Fiber (r * d) r) :
    χ.1 (ν : ZMod (r * d)) = (e χ).1 (ν : ZMod r) := by
  have : NeZero (r * d) := ⟨by positivity⟩
  set t : ℕ := (ν : ZMod (r * d)).val with ht
  have h1 : ((t : ℕ) : ZMod (r * d)) = (ν : ZMod (r * d)) := ZMod.natCast_zmod_val _
  have h2 : ((t : ℕ) : ZMod r) = (ν : ZMod r) := by
    have := congrArg (ZMod.castHom (Nat.dvd_mul_right r d) (ZMod r)) h1
    simpa using this
  have hunit : IsUnit (ν : ZMod (r * d)) := by
    rcases Int.natAbs_eq ν with h | h
    · rw [h, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).mpr hν.symm
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact ((ZMod.isUnit_iff_coprime _ _).mpr hν.symm).neg
  have hcop : Nat.Coprime t d := by
    have hu : IsUnit ((t : ℕ) : ZMod (r * d)) := h1 ▸ hunit
    have h3 := (ZMod.isUnit_iff_coprime t (r * d)).mp hu
    exact (Nat.coprime_mul_iff_right.mp h3).2
  rw [← h1, he χ t, if_pos hcop, mul_one, h2]

lemma fiber_value_nat_full (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (e : Fiber (r * d) r ≃ Prim r)
    (he : ∀ χ, ∀ n : ℕ, χ.1 (n : ZMod (r * d)) =
        (e χ).1 (n : ZMod r) * if Nat.Coprime n d then 1 else 0)
    (χ : Fiber (r * d) r) (N : ℕ) :
    χ.1 (N : ZMod (r * d)) =
      if Nat.Coprime (r * d) N then (e χ).1 (N : ZMod r) else 0 := by
  rw [he χ N]
  by_cases h : Nat.Coprime (r * d) N
  · have hNd : Nat.Coprime N d := (Nat.coprime_mul_iff_left.mp h).2.symm
    rw [if_pos hNd, if_pos h, mul_one]
  · rw [if_neg h]
    by_cases hNd : Nat.Coprime N d
    · rw [if_pos hNd, mul_one]
      have hNr : ¬ Nat.Coprime N r := fun hNr => h (Nat.coprime_mul_iff_left.mpr ⟨hNr.symm, hNd.symm⟩)
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]; exact hNr
    · rw [if_neg hNd, mul_zero]

lemma conductor_fiber_sum (hI : TypeIPlan.Induced)
    (y r : ℕ) (hy : 1 ≤ y) (hr : 1 ≤ r) (hry : r ∣ y)
    (ν : ℤ) (hν : Nat.Coprime y ν.natAbs)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor = r), H s a ν y χ) = P s a ν r y := by
  obtain ⟨d, rfl⟩ := hry
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hy
    · exact h
  obtain ⟨e, he⟩ := hI.2 r d hr hd
  unfold P
  refine (Finset.sum_subtype _ (p := fun χ : DirichletCharacter ℂ (r * d) => χ.conductor = r) (F := inferInstance)
    (fun χ => by simp) _).trans ?_
  refine Eq.trans ?_ (Finset.sum_subtype _ (p := fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive) (F := inferInstance)
    (fun ψ => by simp) _).symm
  apply Fintype.sum_equiv e
  intro χ
  unfold H
  rw [fiber_value_int r d hr hd e he ν hν χ]
  congr 1
  apply Finset.sum_congr rfl
  intro N _
  rw [fiber_value_nat_full r d hr hd e he χ N]
  split_ifs <;> simp

lemma conductor_partition (hI : TypeIPlan.Induced)
    (y Q : ℕ) (hy : 1 ≤ y) (hyQ : y ≤ Q) (T : ℝ)
    (F : DirichletCharacter ℂ y → ℂ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => T < (χ.conductor : ℝ)), F χ) =
      ∑ r ∈ Icc 1 Q, if T < (r : ℝ) then
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
          (fun χ => χ.conductor = r), F χ else 0 := by
  have hmaps : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ y)), χ.conductor ∈ Icc 1 Q := by
    intro χ _
    obtain ⟨h1, h2, -⟩ := hI.1 y hy χ
    exact Finset.mem_Icc.mpr ⟨h1, le_trans (Nat.le_of_dvd (by omega) h2) hyQ⟩
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : T < (r : ℝ)
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro χ hχ
    have hc : χ.conductor = r := (Finset.mem_filter.mp hχ).2
    simp [hc, h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro χ hχ
    have hc : χ.conductor = r := (Finset.mem_filter.mp hχ).2
    simp [hc, h]

lemma tail_at_level (hI : TypeIPlan.Induced)
    (s : Finset ℕ) (a : ℕ → ℂ) (ν : ℤ)
    (y Q : ℕ) (hy : 1 ≤ y) (hyQ : y ≤ Q)
    (hν : Nat.Coprime y ν.natAbs) (T : ℝ) :
    (1 / (y.totient : ℂ)) *
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
          (fun χ => T < (χ.conductor : ℝ)), H s a ν y χ) =
    (1 / (y.totient : ℂ)) *
      ∑ r ∈ Icc 1 Q,
        if T < (r : ℝ) ∧ r ∣ y then P s a ν r y else 0 := by
  congr 1
  rw [conductor_partition hI y Q hy hyQ T (H s a ν y)]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  by_cases h1 : T < (r : ℝ)
  · by_cases h2 : r ∣ y
    · rw [if_pos h1, if_pos ⟨h1, h2⟩, conductor_fiber_sum hI y r hy hr1 h2 ν hν s a]
    · rw [if_pos h1, if_neg (fun h => h2 h.2)]
      apply Finset.sum_eq_zero
      intro χ hχ
      exfalso; apply h2
      have := (Finset.mem_filter.mp hχ).2
      rw [← this]; exact (hI.1 y hy χ).2.1
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

lemma global_as_level_sum (s : Finset ℕ) (a : ℕ → ℂ)
    (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (r : ℕ) :
    B s a Q W ν r =
      ∑ y ∈ Icc 1 Q,
        if r ∣ y then (W y / (y.totient : ℂ)) * P s a ν r y else 0 := by
  unfold B P Vr
  have hR : ∀ y ∈ Icc 1 Q, (if r ∣ y then (W y / (y.totient : ℂ)) *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        (starRingEnd ℂ) (ψ (ν : ZMod r)) *
          ∑ N ∈ s, (if Nat.Coprime y N then a N * ψ (N : ZMod r) else 0) else 0)
      = ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          ∑ N ∈ s, (starRingEnd ℂ) (ψ (ν : ZMod r)) * (a N * ψ (N : ZMod r) *
            (if r ∣ y ∧ Nat.Coprime y N then W y / ((y.totient : ℝ) : ℂ) else 0)) := by
    intro y _
    by_cases h : r ∣ y
    · rw [if_pos h, Finset.mul_sum]; apply Finset.sum_congr rfl; intro ψ _
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro N _
      by_cases hc : Nat.Coprime y N
      · rw [if_pos hc, if_pos ⟨h, hc⟩, Complex.ofReal_natCast]; ring
      · rw [if_neg hc, if_neg (fun h' => hc h'.2)]; ring
    · rw [if_neg h]; symm; apply Finset.sum_eq_zero; intro ψ _; apply Finset.sum_eq_zero; intro N _
      rw [if_neg (fun h' => h h'.1)]; ring
  rw [Finset.sum_congr rfl hR, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ψ _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_filter]

lemma weighted_tail (hI : TypeIPlan.Induced)
    (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) (T : ℝ)
    (hW : ∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) :
    (∑ j ∈ range Q, W (j + 1) * tail X T ν ξ γ lo hi j) =
      ∑ r ∈ Icc 1 Q, if T < (r : ℝ) then
        B (Icc lo hi) (Fb X ξ γ) Q W ν r else 0 := by
  have hlev : ∀ j ∈ range Q, W (j + 1) * tail X T ν ξ γ lo hi j =
      ∑ r ∈ Icc 1 Q, if T < (r : ℝ) ∧ r ∣ (j + 1) then
        (W (j + 1) / ((j + 1).totient : ℂ)) * P (Icc lo hi) (Fb X ξ γ) ν r (j + 1) else 0 := by
    intro j hj
    have hjQ : j + 1 ≤ Q := Finset.mem_range.mp hj
    by_cases hw : W (j + 1) = 0
    · rw [hw, zero_mul]; symm; apply Finset.sum_eq_zero; intro r _; simp
    · have hν := hW (j + 1) hw
      have key := tail_at_level hI (Icc lo hi) (Fb X ξ γ) ν (j + 1) Q (by omega) hjQ hν T
      have ht : tail X T ν ξ γ lo hi j = (1 / ((j + 1).totient : ℂ)) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => T < (χ.conductor : ℝ)), H (Icc lo hi) (Fb X ξ γ) ν (j + 1) χ := by
        unfold tail H; rw [Complex.ofReal_natCast]
      rw [ht, key, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      split_ifs <;> simp [div_eq_mul_inv]
  rw [Finset.sum_congr rfl hlev, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  by_cases h : T < (r : ℝ)
  · simp only [h, true_and, if_true]
    rw [global_as_level_sum]
    have hI' : Icc 1 Q = Ico (0 + 1) (Q + 1) := by ext x; simp
    rw [hI', ← Finset.sum_Ico_add', Finset.range_eq_Ico]
  · simp [h]

theorem errorIdentity_from_inputs (hO : TypeIPlan.Orthogonality)
    (hI : TypeIPlan.Induced) : TypeIPlan.ErrorIdentity := by
  intro X Q W ν ξ γ lo hi R0 hR0 hW
  rw [hO X Q W ν ξ γ lo hi hW]
  exact (main_difference X Q W ν ξ γ lo hi R0 hR0).trans
    (weighted_tail hI X Q W ν ξ γ lo hi R0 hW).symm

end
end ErrorId900

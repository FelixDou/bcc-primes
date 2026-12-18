import PinsB3

/-! Proof of `BoxB3.SumBound` (node n13) with `C = 16`.

Write `ξ = c/d + β`; then `|β| ≤ 1/(dq) ≤ 1/d²`, so `(d - 1)|β| < 1/d`.
Cover `{h : |h| ≤ 2A} = [-m, m]` (`m = ⌊2A⌋`) by `nb = ⌊(2m + d)/d⌋ ≤ 4A/d + 1` blocks of `d`
consecutive integers. In the block `h = h₀ + j` (`0 ≤ j < d`) put `u = d h₀ β`, `F = ⌊u⌋` and
`k_j = ((h₀ + j)c + F) mod d`. Then `hξ ≡ (k_j + u - F)/d + jβ (mod 1)` with `0 ≤ u - F < 1` and
`|jβ| < 1/d`, so `‖hξ‖ > min(k_j, d - 1 - k_j)/d - 1/d`, and
`mterm B (hξ) ≤ wt k_j + wt (d - 1 - k_j)`, where `wt k = B` for `k ≤ 1` and `wt k = d/(k - 1)`
for `k ≥ 2`. Since `gcd(c, d) = 1`, `j ↦ k_j` is injective on `[0, d)`, so the block sum is
`≤ 2 ∑_{k<d} wt k ≤ 2 (2B + d H_d) ≤ 4B + 2d(1 + log d) ≤ 4(B + d log 2d)`
(`harmonic_le_one_add_log`, `log 2 > 1/2`). Finally
`nb · 4(B + d log 2d) ≤ 16 (A/d + 1)(B + d log 2d)`. -/

namespace BoxB3

open Finset

/-! ### The distance to the nearest integer -/

lemma dZ_le_abs (x : ℝ) (n : ℤ) : dZ x ≤ |x - n| := round_le x n

lemma dZ_int_add (n : ℤ) (x : ℝ) : dZ ((n : ℝ) + x) = dZ x := by
  unfold dZ
  rw [add_comm, round_add_intCast]
  push_cast
  ring_nf

lemma dZ_sub_abs_le (x e : ℝ) : dZ x - |e| ≤ dZ (x + e) := by
  have h1 : dZ x ≤ |x - ((round (x + e) : ℤ) : ℝ)| := dZ_le_abs x _
  have h2 : |x - ((round (x + e) : ℤ) : ℝ)| ≤
      |x - (x + e)| + |(x + e) - ((round (x + e) : ℤ) : ℝ)| := abs_sub_le _ _ _
  have h3 : |x - (x + e)| = |e| := by
    rw [show x - (x + e) = -e by ring, abs_neg]
  have h4 : dZ (x + e) = |(x + e) - ((round (x + e) : ℤ) : ℝ)| := rfl
  linarith

lemma dZ_ge_min (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : min y (1 - y) ≤ dZ y := by
  unfold dZ
  rcases le_or_gt (round y) 0 with h | h
  · have hr : ((round y : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    calc min y (1 - y) ≤ y := min_le_left _ _
      _ ≤ y - ((round y : ℤ) : ℝ) := by linarith
      _ ≤ |y - ((round y : ℤ) : ℝ)| := le_abs_self _
  · have h' : (1 : ℤ) ≤ round y := by omega
    have hr : (1 : ℝ) ≤ ((round y : ℤ) : ℝ) := by exact_mod_cast h'
    calc min y (1 - y) ≤ 1 - y := min_le_right _ _
      _ ≤ ((round y : ℤ) : ℝ) - y := by linarith
      _ ≤ |y - ((round y : ℤ) : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _

/-! ### The summand -/

lemma mterm_le_B (B x : ℝ) : mterm B x ≤ B := by
  unfold mterm
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma mterm_le_of_le_dZ (B x t : ℝ) (ht : 0 < t) (htx : t ≤ dZ x) : mterm B x ≤ 1 / t := by
  have hx : 0 < dZ x := lt_of_lt_of_le ht htx
  unfold mterm
  rw [if_neg (ne_of_gt hx)]
  calc min B (dZ x)⁻¹ ≤ (dZ x)⁻¹ := min_le_right _ _
    _ ≤ t⁻¹ := inv_anti₀ ht htx
    _ = 1 / t := (one_div t).symm

/-! ### Weights of the residues in one block -/

/-- `B` for `k ≤ 1`, and `D/(k - 1)` for `k ≥ 2`. -/
noncomputable def wt (B D : ℝ) (k : ℕ) : ℝ := if k ≤ 1 then B else D / ((k : ℝ) - 1)

lemma wt_nonneg (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (k : ℕ) : 0 ≤ wt B D k := by
  unfold wt
  split_ifs with h
  · exact hB
  · have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    exact div_nonneg hD (by linarith)

lemma sum_wt_two (B D : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 2), wt B D k = 2 * B + D * (harmonic n : ℝ) := by
  induction n with
  | zero =>
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    simp [wt]
    ring
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_range_succ, ih, harmonic_succ]
    have hw : wt B D (n + 2) = D / ((n : ℝ) + 1) := by
      unfold wt
      rw [if_neg (by omega)]
      congr 1
      push_cast
      ring
    rw [hw]
    push_cast
    ring

/-! ### Residues in one block -/

/-- The residue in `[0, d)` of `(h₀ + j)c + F`. -/
def res (c : ℤ) (d : ℕ) (h0 F : ℤ) (j : ℕ) : ℕ := (((h0 + (j : ℤ)) * c + F) % (d : ℤ)).toNat

lemma res_cast (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (h0 F : ℤ) (j : ℕ) :
    ((res c d h0 F j : ℕ) : ℤ) = ((h0 + (j : ℤ)) * c + F) % (d : ℤ) := by
  unfold res
  apply Int.toNat_of_nonneg
  apply Int.emod_nonneg
  omega

lemma res_lt (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (h0 F : ℤ) (j : ℕ) : res c d h0 F j < d := by
  have h1 := res_cast c d hd h0 F j
  have h2 : ((h0 + (j : ℤ)) * c + F) % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  omega

lemma res_injOn (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (hcop : Int.gcd c d = 1) (h0 F : ℤ) :
    Set.InjOn (res c d h0 F) (range d : Set ℕ) := by
  intro j1 hj1 j2 hj2 heq
  simp only [coe_range, Set.mem_Iio] at hj1 hj2
  have h1 : ((h0 + (j1 : ℤ)) * c + F) % (d : ℤ) = ((h0 + (j2 : ℤ)) * c + F) % (d : ℤ) := by
    rw [← res_cast c d hd h0 F j1, ← res_cast c d hd h0 F j2, heq]
  have hdvd0 : (d : ℤ) ∣ ((h0 + (j2 : ℤ)) * c + F) - ((h0 + (j1 : ℤ)) * c + F) :=
    Int.ModEq.dvd h1
  have e : ((h0 + (j2 : ℤ)) * c + F) - ((h0 + (j1 : ℤ)) * c + F) = c * ((j2 : ℤ) - (j1 : ℤ)) := by
    ring
  rw [e] at hdvd0
  have hcop' : IsCoprime (d : ℤ) c := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm
  have h2 : (d : ℤ) ∣ ((j2 : ℤ) - (j1 : ℤ)) := hcop'.dvd_of_dvd_mul_left hdvd0
  have h3 : |((j2 : ℤ) - (j1 : ℤ))| < (d : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have h4 := Int.eq_zero_of_abs_lt_dvd h2 h3
  omega

/-! ### The pointwise bound in one block -/

lemma pt_bound (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (β : ℝ)
    (hβ : ((d : ℝ) - 1) * |β| < 1 / (d : ℝ)) (B : ℝ) (hB : 0 ≤ B) (h0 : ℤ) (j : ℕ) (hj : j < d) :
    mterm B (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β)) ≤
      wt B d (res c d h0 ⌊(d : ℝ) * (h0 : ℝ) * β⌋ j) +
      wt B d (d - 1 - res c d h0 ⌊(d : ℝ) * (h0 : ℝ) * β⌋ j) := by
  have hD0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (d : ℝ) * (h0 : ℝ) * β := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = ⌊u⌋ := ⟨_, rfl⟩
  rw [← hu, ← hF]
  have hu0 : 0 ≤ u - (F : ℝ) := by have := Int.floor_le u; rw [hF]; linarith
  have hu1 : u - (F : ℝ) < 1 := by have := Int.lt_floor_add_one u; rw [hF]; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = res c d h0 F j := ⟨_, rfl⟩
  rw [← hk]
  have hkcast : ((k : ℕ) : ℤ) = ((h0 + (j : ℤ)) * c + F) % (d : ℤ) := by
    rw [hk]; exact res_cast c d hd h0 F j
  have hkd : k < d := by rw [hk]; exact res_lt c d hd h0 F j
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ((h0 + (j : ℤ)) * c + F) / (d : ℤ) := ⟨_, rfl⟩
  have hNQ : ((h0 + (j : ℤ)) * c + F) % (d : ℤ) + (d : ℤ) * (((h0 + (j : ℤ)) * c + F) / (d : ℤ)) =
      (h0 + (j : ℤ)) * c + F := Int.emod_add_mul_ediv _ _
  rw [← hkcast, ← hQ] at hNQ
  have hNQR : (k : ℝ) + (d : ℝ) * (Q : ℝ) = ((h0 : ℝ) + (j : ℝ)) * (c : ℝ) + (F : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hNQ
    push_cast at this
    linarith
  -- position of `hξ` modulo 1
  have hkey : (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β)) =
      (Q : ℝ) + (((k : ℝ) + (u - F)) / (d : ℝ) + (j : ℝ) * β) := by
    have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hD0
    rw [hu]
    push_cast
    field_simp
    linear_combination (-1 : ℝ) * hNQR
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hkR : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hkd
  have hjR : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj
  have hy0 : 0 ≤ ((k : ℝ) + (u - F)) / (d : ℝ) := div_nonneg (by linarith) (le_of_lt hD0)
  have hy1 : ((k : ℝ) + (u - F)) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hD0]; linarith
  have hjβ : |(j : ℝ) * β| < 1 / (d : ℝ) := by
    rw [abs_mul, Nat.abs_cast]
    calc (j : ℝ) * |β| ≤ ((d : ℝ) - 1) * |β| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < 1 / (d : ℝ) := hβ
  have hdist : min (((k : ℝ) + (u - F)) / (d : ℝ)) (1 - ((k : ℝ) + (u - F)) / (d : ℝ)) - 1 / (d : ℝ)
      < dZ (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β)) := by
    rw [hkey, dZ_int_add]
    have h1 := dZ_sub_abs_le (((k : ℝ) + (u - F)) / (d : ℝ)) ((j : ℝ) * β)
    have h2 := dZ_ge_min (((k : ℝ) + (u - F)) / (d : ℝ)) hy0 hy1
    linarith
  have hya : (k : ℝ) / (d : ℝ) ≤ ((k : ℝ) + (u - F)) / (d : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hD0)
  have hyb : ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) ≤ 1 - ((k : ℝ) + (u - F)) / (d : ℝ) := by
    have e : 1 - ((k : ℝ) + (u - F)) / (d : ℝ) = ((d : ℝ) - (k : ℝ) - (u - F)) / (d : ℝ) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hD0)
  have hbR : (((d - 1 - k : ℕ)) : ℝ) = (d : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  set x : ℝ := ((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β) with hx
  have hm := mterm_le_B B x
  have hwa := wt_nonneg B d hB (le_of_lt hD0) k
  have hwb := wt_nonneg B d hB (le_of_lt hD0) (d - 1 - k)
  by_cases hk1 : k ≤ 1
  · have : wt B d k = B := by unfold wt; rw [if_pos hk1]
    linarith
  by_cases hb1 : d - 1 - k ≤ 1
  · have : wt B d (d - 1 - k) = B := by unfold wt; rw [if_pos hb1]
    linarith
  have hwa' : wt B d k = (d : ℝ) / ((k : ℝ) - 1) := by unfold wt; rw [if_neg hk1]
  have hwb' : wt B d (d - 1 - k) = (d : ℝ) / ((d : ℝ) - 1 - (k : ℝ) - 1) := by
    unfold wt; rw [if_neg hb1, hbR]
  have ha2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hb2 : (2 : ℝ) ≤ (d : ℝ) - 1 - (k : ℝ) := by
    rw [← hbR]; exact_mod_cast (show 2 ≤ d - 1 - k by omega)
  rcases le_total (k : ℝ) ((d : ℝ) - 1 - (k : ℝ)) with hab | hab
  · have hmin : (k : ℝ) / (d : ℝ) ≤
        min (((k : ℝ) + (u - F)) / (d : ℝ)) (1 - ((k : ℝ) + (u - F)) / (d : ℝ)) := by
      apply le_min hya
      calc (k : ℝ) / (d : ℝ) ≤ ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) :=
            div_le_div_of_nonneg_right hab (le_of_lt hD0)
        _ ≤ _ := hyb
    have ht : 0 < ((k : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hD0
    have hle : ((k : ℝ) - 1) / (d : ℝ) ≤ dZ x := by
      have : ((k : ℝ) - 1) / (d : ℝ) = (k : ℝ) / (d : ℝ) - 1 / (d : ℝ) := by ring
      linarith
    have h5 := mterm_le_of_le_dZ B x _ ht hle
    rw [one_div_div] at h5
    linarith
  · have hmin : ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) ≤
        min (((k : ℝ) + (u - F)) / (d : ℝ)) (1 - ((k : ℝ) + (u - F)) / (d : ℝ)) := by
      apply le_min _ hyb
      calc ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) ≤ (k : ℝ) / (d : ℝ) :=
            div_le_div_of_nonneg_right hab (le_of_lt hD0)
        _ ≤ _ := hya
    have ht : 0 < ((d : ℝ) - 1 - (k : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hD0
    have hle : ((d : ℝ) - 1 - (k : ℝ) - 1) / (d : ℝ) ≤ dZ x := by
      have : ((d : ℝ) - 1 - (k : ℝ) - 1) / (d : ℝ) =
          ((d : ℝ) - 1 - (k : ℝ)) / (d : ℝ) - 1 / (d : ℝ) := by ring
      linarith
    have h5 := mterm_le_of_le_dZ B x _ ht hle
    rw [one_div_div] at h5
    linarith

/-! ### One block -/

lemma block (c : ℤ) (d : ℕ) (hd : 1 ≤ d) (hcop : Int.gcd c d = 1) (β : ℝ)
    (hβ : ((d : ℝ) - 1) * |β| < 1 / (d : ℝ)) (B : ℝ) (hB : 0 ≤ B) (h0 : ℤ) :
    ∑ j ∈ range d, mterm B (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β)) ≤
      2 * ∑ k ∈ range d, wt B d k := by
  have hD0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = ⌊(d : ℝ) * (h0 : ℝ) * β⌋ := ⟨_, rfl⟩
  calc ∑ j ∈ range d, mterm B (((h0 + (j : ℤ) : ℤ) : ℝ) * ((c : ℝ) / (d : ℝ) + β))
      ≤ ∑ j ∈ range d, (wt B d (res c d h0 F j) + wt B d (d - 1 - res c d h0 F j)) := by
        apply sum_le_sum
        intro j hj
        rw [hF]
        exact pt_bound c d hd β hβ B hB h0 j (mem_range.mp hj)
    _ = ∑ k ∈ (range d).image (res c d h0 F), (wt B d k + wt B d (d - 1 - k)) := by
        rw [sum_image (res_injOn c d hd hcop h0 F)]
    _ ≤ ∑ k ∈ range d, (wt B d k + wt B d (d - 1 - k)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [mem_image] at hk
          obtain ⟨j, _, rfl⟩ := hk
          exact mem_range.mpr (res_lt c d hd h0 F j)
        · intro k _ _
          exact add_nonneg (wt_nonneg B d hB hD0 k) (wt_nonneg B d hB hD0 _)
    _ = 2 * ∑ k ∈ range d, wt B d k := by
        rw [sum_add_distrib, sum_range_reflect (wt B (d : ℝ)) d]
        ring

/-! ### Covering `[-m, m]` by blocks -/

lemma blocks_sum (f : ℤ → ℝ) (d : ℕ) (K : ℝ) (hK : ∀ h0 : ℤ, ∑ j ∈ range d, f (h0 + (j : ℤ)) ≤ K)
    (a : ℤ) (n : ℕ) : ∑ i ∈ range (n * d), f (a + (i : ℤ)) ≤ (n : ℝ) * K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * d = n * d + d by ring, sum_range_add]
    have h1 := hK (a + ((n * d : ℕ) : ℤ))
    have e : ∀ x ∈ range d, f (a + ((n * d + x : ℕ) : ℤ)) =
        f ((a + ((n * d : ℕ) : ℤ)) + (x : ℤ)) := by
      intro x _; congr 1; push_cast; ring
    rw [sum_congr rfl e]
    have e2 : ((n + 1 : ℕ) : ℝ) * K = (n : ℝ) * K + K := by push_cast; ring
    rw [e2]
    linarith

lemma icc_le_range (f : ℤ → ℝ) (hf : ∀ h, 0 ≤ f h) (m L : ℕ) (hL : 2 * m + 1 ≤ L) :
    ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), f h ≤ ∑ i ∈ range L, f (-(m : ℤ) + (i : ℤ)) := by
  have hsub : Icc (-(m : ℤ)) (m : ℤ) ⊆ (range L).image (fun i : ℕ => -(m : ℤ) + (i : ℤ)) := by
    intro h hh
    rw [mem_Icc] at hh
    rw [mem_image]
    refine ⟨(h + m).toNat, ?_, ?_⟩
    · rw [mem_range]; omega
    · omega
  have hinj : Set.InjOn (fun i : ℕ => -(m : ℤ) + (i : ℤ)) (range L : Set ℕ) := by
    intro x _ y _ hxy
    simp only at hxy
    omega
  calc ∑ h ∈ Icc (-(m : ℤ)) (m : ℤ), f h
      ≤ ∑ h ∈ (range L).image (fun i : ℕ => -(m : ℤ) + (i : ℤ)), f h :=
        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)
    _ = ∑ i ∈ range L, f (-(m : ℤ) + (i : ℤ)) := sum_image hinj

/-! ### The bound -/

theorem sumBound : SumBound := by
  intro c d q ξ A B hd hcop hdq hξ hA hB
  have hD1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < (d : ℝ) := by linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ξ - (c : ℝ) / (d : ℝ) := ⟨_, rfl⟩
  have hξeq : ξ = (c : ℝ) / (d : ℝ) + β := by rw [hβdef]; ring
  rw [← hβdef] at hξ
  have hβ1 : |β| ≤ 1 / ((d : ℝ) * (d : ℝ)) := by
    calc |β| ≤ 1 / ((d : ℝ) * q) := hξ
      _ ≤ 1 / ((d : ℝ) * (d : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hdq (le_of_lt hD0)
  have hβ : ((d : ℝ) - 1) * |β| < 1 / (d : ℝ) := by
    calc ((d : ℝ) - 1) * |β| ≤ ((d : ℝ) - 1) * (1 / ((d : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hβ1 (by linarith)
      _ < 1 / (d : ℝ) := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) hD0]
          nlinarith
  -- logarithms
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hD1
  have hlog2d : Real.log (2 * (d : ℝ)) = Real.log 2 + Real.log (d : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hD0)
  have h6 : (d : ℝ) * (1 / 2) ≤ (d : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (le_of_lt hD0)
  have h7 : 0 ≤ (d : ℝ) * Real.log (d : ℝ) := mul_nonneg (le_of_lt hD0) hlogd
  have hW : (d : ℝ) * Real.log (2 * (d : ℝ)) = (d : ℝ) * Real.log 2 + (d : ℝ) * Real.log (d : ℝ) := by
    rw [hlog2d]; ring
  -- one block
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * (B + (d : ℝ) * Real.log (2 * (d : ℝ))) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hblock : ∀ h0 : ℤ, ∑ j ∈ range d, mterm B (((h0 + (j : ℤ) : ℤ) : ℝ) * ξ) ≤ K := by
    intro h0
    rw [hξeq]
    have h1 := block c d hd hcop β hβ B hB h0
    have h2 : ∑ k ∈ range d, wt B d k ≤ ∑ k ∈ range (d + 2), wt B d k :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        (fun k _ _ => wt_nonneg B d hB (le_of_lt hD0) k)
    have h3 := sum_wt_two B d d
    have h4 : (harmonic d : ℝ) ≤ 1 + Real.log (d : ℝ) := harmonic_le_one_add_log d
    have h5 : (d : ℝ) * (harmonic d : ℝ) ≤ (d : ℝ) * (1 + Real.log (d : ℝ)) :=
      mul_le_mul_of_nonneg_left h4 (le_of_lt hD0)
    have h5' : (d : ℝ) * (1 + Real.log (d : ℝ)) = (d : ℝ) + (d : ℝ) * Real.log (d : ℝ) := by ring
    rw [hK, hW]
    linarith
  -- the box `[-m, m]`
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ⌊2 * A⌋ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Int.floor_nonneg.mpr (by linarith)
  have hMle : (M : ℝ) ≤ 2 * A := by rw [hM]; exact Int.floor_le _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M.toNat := ⟨_, rfl⟩
  have hmM : ((m : ℕ) : ℤ) = M := by rw [hm]; exact Int.toNat_of_nonneg hM0
  have hmR : (m : ℝ) ≤ 2 * A := by
    have : ((m : ℤ) : ℝ) = (M : ℝ) := by rw [hmM]
    push_cast at this
    linarith
  have hbox : symBox (2 * A) = Icc (-(m : ℤ)) (m : ℤ) := by
    unfold symBox; rw [hmM, hM]
  -- the number of blocks
  obtain ⟨nb, hnb⟩ : ∃ nb : ℕ, nb = (2 * m + d) / d := ⟨_, rfl⟩
  have hnb1 : nb * d ≤ 2 * m + d := by rw [hnb]; exact Nat.div_mul_le_self _ _
  have hnb2 : 2 * m + 1 ≤ nb * d := by
    have h1 := Nat.div_add_mod (2 * m + d) d
    have h2 := Nat.mod_lt (2 * m + d) (show 0 < d by omega)
    rw [← hnb] at h1
    obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (2 * m + d) % d := ⟨_, rfl⟩
    rw [← hr] at h1 h2
    rw [Nat.mul_comm nb d]
    omega
  have hnbR : (nb : ℝ) * (d : ℝ) ≤ 2 * (m : ℝ) + (d : ℝ) := by exact_mod_cast hnb1
  have hnbA : (nb : ℝ) ≤ 4 * (A / (d : ℝ) + 1) := by
    have e : 4 * (A / (d : ℝ) + 1) = (4 * A + 4 * (d : ℝ)) / (d : ℝ) := by field_simp
    rw [e, le_div_iff₀ hD0]
    linarith
  -- assemble
  rw [hbox]
  have hf : ∀ h : ℤ, 0 ≤ mterm B ((h : ℝ) * ξ) := fun h => mterm_nonneg B _ hB
  have step1 := icc_le_range (fun h : ℤ => mterm B ((h : ℝ) * ξ)) hf m (nb * d) hnb2
  have step2 := blocks_sum (fun h : ℤ => mterm B ((h : ℝ) * ξ)) d K hblock (-(m : ℤ)) nb
  have step3 : (nb : ℝ) * K ≤ 4 * (A / (d : ℝ) + 1) * K := mul_le_mul_of_nonneg_right hnbA hK0
  have step4 : 4 * (A / (d : ℝ) + 1) * K =
      16 * ((A / (d : ℝ) + 1) * (B + (d : ℝ) * Real.log (2 * (d : ℝ)))) := by
    rw [hK]; ring
  linarith

end BoxB3

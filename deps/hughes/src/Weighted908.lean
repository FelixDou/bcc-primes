import TypeIPlan

/-!
WeightedTail (n31) from LsBody (n12), HolderStep (n22), ConductorMoments (n28) and
TailFirstMoment (n30). proof module, unit. Fresh namespace `Price908`.

Route (n42, steps P6-P8): with T = f^(1/10) and n the least index with T ≤ R0 * 2^n
(`Nat.find`), S = R0 * 2^n lies in [T, 2T]. The exact split
 tail(R0) = ∑_{i<n} chunk(R0 * 2^i) + tail(S)
gives ‖tail(R0)‖ ≤ ∑_{i<n} ‖chunk(R0 * 2^i)‖ + ‖tail(S)‖. Each chunk has R0 * 2^i < T, so
LsBody's f^(-1/2) is at most 1/(R0 * 2^i); HolderStep with ConductorMoments (a) gives
M x L^((E+6)/3) (R0 * 2^i)^(-1/3), and the sum over i is geometric in 2^(-1/3) ≤ 4/5.
The last tail uses ConductorMoments (b) at S ≤ 2T and TailFirstMoment (characters with
conductor above S are among those above T): M x L^((E+8)/3) T^(-1/3) ≤ ... R0^(-1/3).
D = (E+8)/3 is chosen right after ConductorMoments' E(k), before K0.
-/

namespace Price908

open Finset TypeI TypeIPlan Dirty

/-- Reindex `Icc 1 Q` as `range Q`, `y = j + 1`. -/
lemma sum_Icc_one_eq_range (Q : ℕ) (F : ℕ → ℝ) :
    ∑ y ∈ Icc 1 Q, F y = ∑ j ∈ range Q, F (j + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

/-- HolderStep, read on `range Q` with modulus `j + 1`. -/
lemma holder_range (hH : TypeIPlan.HolderStep) (Q k : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * g j ≤
      (∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ (3 : ℕ) * g j) ^ (1 / 3 : ℝ) *
        (∑ j ∈ range Q, g j) ^ (2 / 3 : ℝ) := by
  have h := hH Q k (fun y => g (y - 1)) (fun y _ => hg _)
  simp only [sum_Icc_one_eq_range, Nat.add_sub_cancel] at h
  exact h

/-- The exponent algebra: a ≤ u R L^α and b ≤ u L^β R⁻¹ give
a^(1/3) b^(2/3) ≤ u L^((α + 2β)/3) R^(-1/3). -/
lemma rpow_combine (u R L α β a b : ℝ) (hu : 0 < u) (hR : 0 < R) (hL : 0 < L)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ u * R * L ^ α) (hb : b ≤ u * L ^ β * R⁻¹) :
    a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) ≤ u * L ^ ((α + 2 * β) / 3) * R ^ (-(1 / 3 : ℝ)) := by
  have hLa : 0 ≤ L ^ α := Real.rpow_nonneg hL.le _
  have hLb : 0 ≤ L ^ β := Real.rpow_nonneg hL.le _
  have h1 : a ^ (1 / 3 : ℝ) ≤ (u * R * L ^ α) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow ha0 ha (by norm_num)
  have h2 : b ^ (2 / 3 : ℝ) ≤ (u * L ^ β * R⁻¹) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hb0 hb (by norm_num)
  have eu : u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) = u := by
    rw [← Real.rpow_add hu]; norm_num
  have eL : L ^ (α * (1 / 3)) * L ^ (β * (2 / 3)) = L ^ ((α + 2 * β) / 3) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have eR : R ^ (1 / 3 : ℝ) * (R ^ (2 / 3 : ℝ))⁻¹ = R ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg hR.le, ← Real.rpow_add hR]; norm_num
  have e : (u * R * L ^ α) ^ (1 / 3 : ℝ) * (u * L ^ β * R⁻¹) ^ (2 / 3 : ℝ) =
      u * L ^ ((α + 2 * β) / 3) * R ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hLa, Real.mul_rpow hu.le hR.le,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hR.le), Real.mul_rpow hu.le hLb,
      ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le, Real.inv_rpow hR.le]
    calc u ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ) * L ^ (α * (1 / 3)) *
          (u ^ (2 / 3 : ℝ) * L ^ (β * (2 / 3)) * (R ^ (2 / 3 : ℝ))⁻¹)
        = (u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) * (L ^ (α * (1 / 3)) * L ^ (β * (2 / 3))) *
            (R ^ (1 / 3 : ℝ) * (R ^ (2 / 3 : ℝ))⁻¹) := by ring
      _ = u * L ^ ((α + 2 * β) / 3) * R ^ (-(1 / 3 : ℝ)) := by rw [eu, eL, eR]
  calc a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ)
      ≤ (u * R * L ^ α) ^ (1 / 3 : ℝ) * (u * L ^ β * R⁻¹) ^ (2 / 3 : ℝ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hb0 _) (Real.rpow_nonneg (by positivity) _)
    _ = u * L ^ ((α + 2 * β) / 3) * R ^ (-(1 / 3 : ℝ)) := e

/-- The exact one-step split of a tail: conductors in (R, 2R] and above 2R. -/
lemma tail_eq_chunk_add (X : Data) (R : ℝ) (hR : 0 ≤ R) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) :
    tail X R ν ξ γ lo hi j = chunk X R ν ξ γ lo hi j + tail X (2 * R) ν ξ γ lo hi j := by
  unfold tail chunk
  rw [← mul_add]
  congr 1
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases h1 : R < (χ.conductor : ℝ)
  · by_cases h2 : (χ.conductor : ℝ) ≤ 2 * R
    · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg (by linarith), add_zero]
    · rw [if_pos h1, if_neg (fun h => h2 h.2), if_pos (by linarith), zero_add]
  · rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg (by linarith), add_zero]

/-- Iterated split, as a norm inequality (no monotonicity of complex tails is used). -/
lemma norm_tail_le_split (X : Data) (R0 : ℝ) (hR0 : 0 ≤ R0) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) (n : ℕ) :
    ‖tail X R0 ν ξ γ lo hi j‖ ≤
      ∑ i ∈ range n, ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
        ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ R0 * 2 ^ n := mul_nonneg hR0 (by positivity)
    have e := tail_eq_chunk_add X (R0 * 2 ^ n) hp ν ξ γ lo hi j
    have e2 : R0 * 2 ^ (n + 1) = 2 * (R0 * 2 ^ n) := by ring
    have h3 : ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ ≤
        ‖chunk X (R0 * 2 ^ n) ν ξ γ lo hi j‖ + ‖tail X (2 * (R0 * 2 ^ n)) ν ξ γ lo hi j‖ := by
      rw [e]; exact norm_add_le _ _
    rw [sum_range_succ, e2]
    linarith

/-- The norm of `1/φ(j+1)` as a complex number. -/
lemma norm_inv_totient (j : ℕ) :
    ‖(1 / (((j + 1).totient : ℝ) : ℂ))‖ = 1 / ((j + 1).totient : ℝ) := by
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- A complex character sum with weights `conj (χ ν)` is bounded by the sum of norms. -/
lemma norm_weighted_le (j : ℕ) (s : Finset (DirichletCharacter ℂ (j + 1))) (ν : ℤ)
    (S : DirichletCharacter ℂ (j + 1) → ℂ) :
    ‖(1 / (((j + 1).totient : ℝ) : ℂ)) *
        ∑ χ ∈ s, (starRingEnd ℂ) (χ (ν : ZMod (j + 1))) * S χ‖ ≤
      (1 / ((j + 1).totient : ℝ)) * ∑ χ ∈ s, ‖S χ‖ := by
  rw [norm_mul, norm_inv_totient]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun χ _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  calc ‖χ (ν : ZMod (j + 1))‖ * ‖S χ‖ ≤ 1 * ‖S χ‖ :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
    _ = ‖S χ‖ := one_mul _

lemma norm_chunk_le (X : Data) (R : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi j : ℕ) :
    ‖chunk X R ν ξ γ lo hi j‖ ≤ (1 / ((j + 1).totient : ℝ)) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
          (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
        ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ :=
  norm_weighted_le j _ ν _

/-- The last tail above S ≥ T is bounded by the absolute mass above T. -/
lemma norm_tail_le_abs (X : Data) (S T : ℝ) (hTS : T ≤ S) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) :
    ‖tail X S ν ξ γ lo hi j‖ ≤ (1 / ((j + 1).totient : ℝ)) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
          (fun χ => T < (χ.conductor : ℝ)),
        ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ := by
  refine le_trans (norm_weighted_le j _ ν _) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg
  · intro χ hχ
    rw [mem_filter] at hχ ⊢
    exact ⟨hχ.1, lt_of_le_of_lt hTS hχ.2⟩
  · intro χ _ _
    exact norm_nonneg _

/-- The geometric sum in 2^(-1/3): at most 5. -/
lemma geom_third_le (n : ℕ) :
    ∑ i ∈ range n, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ i ≤ 5 := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq3 : q ^ 3 = 1 / 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq45 : q ≤ 4 / 5 := by
    by_contra hc
    push Not at hc
    have : (4 / 5 : ℝ) ^ 3 < q ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    rw [hq3] at this
    norm_num at this
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq0 hq1
  rw [← range_eq_Ico, pow_zero] at hg
  refine le_trans hg ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- (R0 * 2^i)^(-1/3) = R0^(-1/3) * (2^(-1/3))^i. -/
lemma rpow_dyadic (R0 : ℝ) (hR0 : 0 ≤ R0) (i : ℕ) :
    (R0 * 2 ^ i) ^ (-(1 / 3 : ℝ)) = R0 ^ (-(1 / 3 : ℝ)) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ i := by
  rw [Real.mul_rpow hR0 (by positivity), ← Real.rpow_natCast (2 : ℝ) i,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm (i : ℝ)]

/-- n12 + n22 + n28 + n30 ⟹ n31, with D = (E + 8)/3 where E is ConductorMoments' exponent. -/
theorem weightedTail_of (h12 : TypeI.LsBody) (h22 : TypeIPlan.HolderStep)
    (h28 : TypeIPlan.ConductorMoments) (h30 : TypeIPlan.TailFirstMoment) :
    TypeIPlan.WeightedTail := by
  intro k hk
  obtain ⟨E, hE0, hE⟩ := h28 k hk
  refine ⟨(E + 8) / 3, div_nonneg (by linarith) (by norm_num), ?_⟩
  intro K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨CM, xM, -, -, hM⟩ := hE K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨CL, xL, hL⟩ := h12 K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨CT, xT, -, -, hT⟩ := h30 K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * (|CM| + |CL| + |CT| + 1) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; positivity
  have hCM2 : 2 * |CM| ≤ M := by
    have := abs_nonneg CL; have := abs_nonneg CT; rw [hMdef]; linarith
  have hCL2 : 2 * |CL| ≤ M := by
    have := abs_nonneg CM; have := abs_nonneg CT; rw [hMdef]; linarith
  have hCTM : CT ≤ M := by
    have := abs_nonneg CM; have := abs_nonneg CL; have := le_abs_self CT; rw [hMdef]; linarith
  refine ⟨6 * M, max (max xM xL) (max xT 3), by positivity,
    le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro x hx X hX f R0 ξ γ lo hi hB hV hR1 hRf hξ hγ hlo hhi
  have hxM : xM ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxL : xL ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxT : xT ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hf1 : (1 : ℝ) ≤ f := hB.1
  have hf0 : (0 : ℝ) < f := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlog0 : (0 : ℝ) < Real.log x := by linarith
  have hMx : 0 < M * x := mul_pos hM0 hx0
  have hR00 : (0 : ℝ) < R0 := by linarith
  obtain ⟨hMa, hMb⟩ := hM x hxM X hX f ξ γ lo hi hB hV hξ hγ hlo hhi
  set L := Real.log x with hLdef
  set Q := ⌊x ^ (9 / 20 : ℝ)⌋₊ with hQdef
  set T := f ^ (1 / 10 : ℝ) with hTdef
  have hT1 : (1 : ℝ) ≤ T := Real.one_le_rpow hf1 (by norm_num)
  have hT0 : (0 : ℝ) < T := by linarith
  -- the stopping index: the least n with T ≤ R0 * 2^n
  have hex : ∃ n : ℕ, T ≤ R0 * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have : (2 : ℝ) ^ n ≤ R0 * 2 ^ n := le_mul_of_one_le_left (by positivity) hR1
    linarith
  obtain ⟨n, hS, hlt⟩ : ∃ n : ℕ, T ≤ R0 * 2 ^ n ∧ ∀ i < n, R0 * 2 ^ i < T :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => lt_of_not_ge (Nat.find_min hex hi)⟩
  have hS2 : R0 * 2 ^ n ≤ 2 * T := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, mul_one]; linarith
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 := hlt m (by omega)
      have e : R0 * 2 ^ (m + 1) = 2 * (R0 * 2 ^ m) := by ring
      rw [hm, e]
      linarith
  have hSge1 : (1 : ℝ) ≤ R0 * 2 ^ n := le_trans hT1 hS
  have hS0 : (0 : ℝ) < R0 * 2 ^ n := by linarith
  -- each complete chunk below T
  have hchunk : ∀ i < n,
      ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ ≤
        M * x * L ^ ((E + 2 * 3) / 3) * (R0 * 2 ^ i) ^ (-(1 / 3 : ℝ)) := by
    intro i hin
    have hRi1 : (1 : ℝ) ≤ R0 * 2 ^ i :=
      le_trans hR1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
    have hRi0 : (0 : ℝ) < R0 * 2 ^ i := by linarith
    have hRiT : R0 * 2 ^ i < T := hlt i hin
    refine le_trans (holder_range h22 Q k (fun j => ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖)
      (fun j => norm_nonneg _)) ?_
    refine rpow_combine (M * x) (R0 * 2 ^ i) L E 3 _ _ hMx hRi0 hlog0 ?_ ?_ ?_ ?_
    · exact sum_nonneg fun j _ => mul_nonneg (by positivity) (norm_nonneg _)
    · exact sum_nonneg fun j _ => norm_nonneg _
    · refine le_trans (hMa (R0 * 2 ^ i) hRi1) ?_
      have hLE : 0 ≤ L ^ E := Real.rpow_nonneg hlog0.le E
      have hnn : 0 ≤ x * (R0 * 2 ^ i) * L ^ E := mul_nonneg (mul_nonneg hx0.le hRi0.le) hLE
      have hCMle : CM ≤ M := by have := le_abs_self CM; have := abs_nonneg CM; linarith
      calc CM * x * (R0 * 2 ^ i) * L ^ E = CM * (x * (R0 * 2 ^ i) * L ^ E) := by ring
        _ ≤ M * (x * (R0 * 2 ^ i) * L ^ E) := mul_le_mul_of_nonneg_right hCMle hnn
        _ = M * x * (R0 * 2 ^ i) * L ^ E := by ring
    · have hLs := hL x hxL X hX f (R0 * 2 ^ i) ξ γ lo hi hB hRi1 hξ hγ hlo hhi
      have hfR : f ^ (-(1 / 2 : ℝ)) ≤ (R0 * 2 ^ i)⁻¹ := by
        rw [Real.rpow_neg hf0.le]
        apply inv_anti₀ hRi0
        have : T ≤ f ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num)
        linarith
      have hL3 : 0 ≤ L ^ (3 : ℝ) := Real.rpow_nonneg hlog0.le _
      have hfp : 0 ≤ f ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hf0.le _
      have hRinv : 0 ≤ (R0 * 2 ^ i)⁻¹ := inv_nonneg.mpr hRi0.le
      have hxL3 : 0 ≤ x * L ^ (3 : ℝ) := mul_nonneg hx0.le hL3
      have h1 : (R0 * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ)) ≤ 2 * (R0 * 2 ^ i)⁻¹ := by linarith
      calc ∑ j ∈ range Q, ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖
          ≤ ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
                  (fun χ => R0 * 2 ^ i < (χ.conductor : ℝ) ∧
                    (χ.conductor : ℝ) ≤ 2 * (R0 * 2 ^ i)),
                ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ :=
            sum_le_sum fun j _ => norm_chunk_le X _ ν ξ γ lo hi j
        _ ≤ CL * x * L ^ (3 : ℝ) * ((R0 * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) := hLs
        _ = CL * (x * L ^ (3 : ℝ)) * ((R0 * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ |CL| * (x * L ^ (3 : ℝ)) * (2 * (R0 * 2 ^ i)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self CL) hxL3) h1
              (add_nonneg hRinv hfp) (mul_nonneg (abs_nonneg CL) hxL3)
        _ = (2 * |CL|) * (x * L ^ (3 : ℝ) * (R0 * 2 ^ i)⁻¹) := by ring
        _ ≤ M * (x * L ^ (3 : ℝ) * (R0 * 2 ^ i)⁻¹) :=
            mul_le_mul_of_nonneg_right hCL2 (mul_nonneg hxL3 hRinv)
        _ = M * x * L ^ (3 : ℝ) * (R0 * 2 ^ i)⁻¹ := by ring
  -- the whole tail above S = R0 * 2^n ∈ [T, 2T]
  have htailS :
      ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ ≤
        M * x * L ^ ((E + 2 * 4) / 3) * T ^ (-(1 / 3 : ℝ)) := by
    refine le_trans (holder_range h22 Q k (fun j => ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖)
      (fun j => norm_nonneg _)) ?_
    refine rpow_combine (M * x) T L E 4 _ _ hMx hT0 hlog0 ?_ ?_ ?_ ?_
    · exact sum_nonneg fun j _ => mul_nonneg (by positivity) (norm_nonneg _)
    · exact sum_nonneg fun j _ => norm_nonneg _
    · refine le_trans (hMb (R0 * 2 ^ n) hSge1) ?_
      have hLE : 0 ≤ L ^ E := Real.rpow_nonneg hlog0.le E
      calc CM * x * (R0 * 2 ^ n) * L ^ E ≤ |CM| * x * (2 * T) * L ^ E := by
            apply mul_le_mul_of_nonneg_right _ hLE
            exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self CM) hx0.le) hS2 hS0.le
              (mul_nonneg (abs_nonneg CM) hx0.le)
        _ = (2 * |CM|) * (x * T * L ^ E) := by ring
        _ ≤ M * (x * T * L ^ E) :=
            mul_le_mul_of_nonneg_right hCM2 (mul_nonneg (mul_nonneg hx0.le hT0.le) hLE)
        _ = M * x * T * L ^ E := by ring
    · have hTF := hT x hxT X hX f ξ γ lo hi hB hξ hγ hlo hhi
      have hfT : f ^ (-(1 / 10 : ℝ)) = T⁻¹ := by rw [hTdef, Real.rpow_neg hf0.le]
      have hL4 : 0 ≤ L ^ (4 : ℝ) := Real.rpow_nonneg hlog0.le _
      have hTinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT0.le
      calc ∑ j ∈ range Q, ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖
          ≤ ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
                  (fun χ => T < (χ.conductor : ℝ)),
                ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ :=
            sum_le_sum fun j _ => norm_tail_le_abs X _ T hS ν ξ γ lo hi j
        _ ≤ CT * x * L ^ (4 : ℝ) * f ^ (-(1 / 10 : ℝ)) := hTF
        _ = CT * (x * L ^ (4 : ℝ) * T⁻¹) := by rw [hfT]; ring
        _ ≤ M * (x * L ^ (4 : ℝ) * T⁻¹) :=
            mul_le_mul_of_nonneg_right hCTM (mul_nonneg (mul_nonneg hx0.le hL4) hTinv)
        _ = M * x * L ^ (4 : ℝ) * T⁻¹ := by ring
  -- the exact split, summed with the weights tau_k
  have hsplit :
      ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖ ≤
        ∑ i ∈ range n, ∑ j ∈ range Q,
            (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
          ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := by
    calc ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖
        ≤ ∑ j ∈ range Q, (tau k (j + 1) : ℝ) *
            (∑ i ∈ range n, ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
              ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖) := by
          apply sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (norm_tail_le_split X R0 hR00.le ν ξ γ lo hi j n)
            (by positivity)
      _ = ∑ j ∈ range Q, ∑ i ∈ range n,
              (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
            ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro j _
          rw [mul_add, mul_sum]
      _ = ∑ i ∈ range n, ∑ j ∈ range Q,
              (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
            ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := by
          rw [sum_comm]
  -- assemble
  have hLD : 0 ≤ L ^ ((E + 8) / 3) := Real.rpow_nonneg hlog0.le _
  have hR0p : 0 ≤ R0 ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hR00.le _
  have hG : 0 ≤ M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg (mul_nonneg hMx.le hLD) hR0p
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  calc ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖
      ≤ ∑ i ∈ range n, ∑ j ∈ range Q,
            (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
          ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := hsplit
    _ ≤ ∑ i ∈ range n, M * x * L ^ ((E + 2 * 3) / 3) * (R0 * 2 ^ i) ^ (-(1 / 3 : ℝ)) +
          M * x * L ^ ((E + 2 * 4) / 3) * T ^ (-(1 / 3 : ℝ)) :=
        add_le_add (sum_le_sum fun i hin => hchunk i (mem_range.mp hin)) htailS
    _ ≤ ∑ i ∈ range n, M * x * L ^ ((E + 8) / 3) *
            (R0 ^ (-(1 / 3 : ℝ)) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ i) +
          M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) := by
        apply add_le_add
        · apply sum_le_sum
          intro i _
          rw [rpow_dyadic R0 hR00.le i]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hR0p (pow_nonneg hq0 i))
          apply mul_le_mul_of_nonneg_left _ hMx.le
          exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
        · apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hR00 hRf (by norm_num))
            (Real.rpow_nonneg hT0.le _) (mul_nonneg hMx.le hLD)
          apply mul_le_mul_of_nonneg_left _ hMx.le
          exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    _ = M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) *
            ∑ i ∈ range n, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ i +
          M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) := by
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
    _ ≤ M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) * 5 +
          M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (geom_third_le n) hG
        linarith
    _ = 6 * M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) := by ring

end Price908

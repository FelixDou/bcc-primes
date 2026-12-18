import L2Defs

/-! Proof lemmas for L2.Main (generic 2D lattice box). Definitions are imported from the frozen L2Defs. -/

namespace L2

/-- Real inner product of the two embedded lattice vectors. -/
noncomputable def ip (Y a : ℝ) (u v : ℤ × ℤ) : ℝ :=
  ((u.1 : ℝ) / Y) * ((v.1 : ℝ) / Y) + ((u.2 : ℝ) + (u.1 : ℝ) * a) * ((v.2 : ℝ) + (v.1 : ℝ) * a)

lemma Q_nonneg (Y a : ℝ) (v : ℤ × ℤ) : 0 ≤ Q Y a v := by
  unfold Q; positivity

lemma ip_self (Y a : ℝ) (v : ℤ × ℤ) : ip Y a v v = Q Y a v := by
  unfold ip Q; ring

/-- Lagrange identity: (det_R)^2 + ip^2 = |u|^2 |v|^2, with det_R = det_Z / Y. -/
lemma lagrange {Y : ℝ} (hY : Y ≠ 0) (a : ℝ) (u v : ℤ × ℤ) :
    ((det u v : ℝ) / Y) ^ 2 + (ip Y a u v) ^ 2 = Q Y a u * Q Y a v := by
  unfold det ip Q; push_cast; field_simp; ring

lemma det_sq_le {Y : ℝ} (hY : 0 < Y) (a : ℝ) (u v : ℤ × ℤ) :
    ((det u v : ℝ)) ^ 2 ≤ Y ^ 2 * (Q Y a u * Q Y a v) := by
  have h := lagrange hY.ne' a u v
  have h2 : ((det u v : ℝ) / Y) ^ 2 ≤ Q Y a u * Q Y a v := by nlinarith [sq_nonneg (ip Y a u v)]
  have h3 : ((det u v : ℝ) / Y) ^ 2 = ((det u v : ℝ)) ^ 2 / Y ^ 2 := by rw [div_pow]
  rw [h3, div_le_iff₀ (by positivity)] at h2
  linarith

lemma Q_pos {Y : ℝ} (hY : 0 < Y) (a : ℝ) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : 0 < Q Y a v := by
  rcases lt_or_eq_of_le (Q_nonneg Y a v) with h | h
  · exact h
  · exfalso; apply hv
    have h1 : ((v.1 : ℝ) / Y) ^ 2 = 0 := by
      unfold Q at h; nlinarith [sq_nonneg ((v.1 : ℝ) / Y), sq_nonneg ((v.2 : ℝ) + (v.1 : ℝ) * a)]
    have h2 : ((v.2 : ℝ) + (v.1 : ℝ) * a) ^ 2 = 0 := by
      unfold Q at h; nlinarith [sq_nonneg ((v.1 : ℝ) / Y), sq_nonneg ((v.2 : ℝ) + (v.1 : ℝ) * a)]
    have hl : (v.1 : ℝ) = 0 := by
      have h1' : (v.1 : ℝ) / Y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      rcases div_eq_zero_iff.mp h1' with h | h
      · exact h
      · exact absurd h hY.ne'
    have hh : (v.2 : ℝ) = 0 := by
      have h2' : (v.2 : ℝ) + (v.1 : ℝ) * a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      rw [hl] at h2'; simpa using h2'
    exact Prod.ext (by exact_mod_cast hl) (by exact_mod_cast hh)

/-- Every nonzero lattice vector has Y*len >= 1 when Y >= 1 (no test needed). -/
lemma one_le_Y_mul_len {Y : ℝ} (hY : 1 ≤ Y) (a : ℝ) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    1 ≤ Y * len Y a v := by
  have hY0 : 0 < Y := by linarith
  unfold len
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := by
      intro h2; exact hv (Prod.ext h1 h2)
    have h2r : (1 : ℝ) ≤ |(v.2 : ℝ)| := by
      have : (1 : ℤ) ≤ |v.2| := Int.one_le_abs h2
      exact_mod_cast this
    have hle : |(v.2 : ℝ) + (v.1 : ℝ) * a| ≤ Real.sqrt (Q Y a v) := by
      apply Real.abs_le_sqrt; unfold Q; nlinarith [sq_nonneg ((v.1 : ℝ) / Y)]
    have h1r : (v.1 : ℝ) = 0 := by exact_mod_cast h1
    rw [h1r, zero_mul, add_zero] at hle
    nlinarith
  · have h1r : (1 : ℝ) ≤ |(v.1 : ℝ)| := by
      have : (1 : ℤ) ≤ |v.1| := Int.one_le_abs h1
      exact_mod_cast this
    have hle : |(v.1 : ℝ) / Y| ≤ Real.sqrt (Q Y a v) := by
      apply Real.abs_le_sqrt; unfold Q; nlinarith [sq_nonneg ((v.2 : ℝ) + (v.1 : ℝ) * a)]
    rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0] at hle
    linarith

/-- (G1, lower bound) The first test gives len >= Y^-0.8 for every nonzero vector. -/
theorem lower {Y a : ℝ} (hY : 1 ≤ Y) (ht : Test Y a) {u : ℤ × ℤ} (hu : u ≠ (0, 0)) :
    Y ^ (-0.8 : ℝ) ≤ len Y a u := by
  have hY0 : 0 < Y := by linarith
  have h08 : Y ^ (-0.8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have hA : |(u.1 : ℝ) / Y| ≤ len Y a u := by
    unfold len; apply Real.abs_le_sqrt; unfold Q; nlinarith [sq_nonneg ((u.2 : ℝ) + (u.1 : ℝ) * a)]
  have hB : |(u.2 : ℝ) + (u.1 : ℝ) * a| ≤ len Y a u := by
    unfold len; apply Real.abs_le_sqrt; unfold Q; nlinarith [sq_nonneg ((u.1 : ℝ) / Y)]
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := by
      intro h2; exact hu (Prod.ext h1 h2)
    have h2r : (1 : ℝ) ≤ |(u.2 : ℝ)| := by
      have : (1 : ℤ) ≤ |u.2| := Int.one_le_abs h2
      exact_mod_cast this
    have h1r : (u.1 : ℝ) = 0 := by exact_mod_cast h1
    rw [h1r, zero_mul, add_zero] at hB
    linarith
  · by_cases hsmall : |(u.1 : ℝ)| ≤ Y ^ (0.2 : ℝ)
    · -- tested range
      set ell : ℕ := u.1.natAbs with hell
      have hellr : (ell : ℝ) = |(u.1 : ℝ)| := by
        rw [hell, Nat.cast_natAbs, Int.cast_abs]
      have hell1 : 1 ≤ ell := by
        rw [hell]; exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h1)
      have htest := ht ell hell1 (by rw [hellr]; exact hsmall)
      have hround : |(ell : ℝ) * a - round ((ell : ℝ) * a)| ≤ |(u.2 : ℝ) + (u.1 : ℝ) * a| := by
        rcases le_or_gt 0 (u.1 : ℝ) with hpos | hneg
        · rw [hellr, abs_of_nonneg hpos]
          have := round_le ((u.1 : ℝ) * a) (-u.2)
          calc |(u.1 : ℝ) * a - round ((u.1 : ℝ) * a)| ≤ |(u.1 : ℝ) * a - ((-u.2 : ℤ) : ℝ)| := this
            _ = |(u.2 : ℝ) + (u.1 : ℝ) * a| := by push_cast; ring_nf
        · rw [hellr, abs_of_neg hneg]
          have := round_le (-(u.1 : ℝ) * a) (u.2)
          calc |-(u.1 : ℝ) * a - round (-(u.1 : ℝ) * a)| ≤ |-(u.1 : ℝ) * a - ((u.2 : ℤ) : ℝ)| := this
            _ = |(u.2 : ℝ) + (u.1 : ℝ) * a| := by
              rw [show -(u.1 : ℝ) * a - ((u.2 : ℤ) : ℝ) = -((u.2 : ℝ) + (u.1 : ℝ) * a) by ring,
                abs_neg]
      have h78 : Y ^ (-0.8 : ℝ) ≤ Y ^ (-0.7 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      linarith
    · -- large |l|: first coordinate
      push Not at hsmall
      have hpow : Y ^ (-0.8 : ℝ) = Y ^ (0.2 : ℝ) / Y := by
        rw [← Real.rpow_sub_one hY0.ne']; norm_num
      rw [abs_div, abs_of_pos hY0] at hA
      have : Y ^ (0.2 : ℝ) / Y < |(u.1 : ℝ)| / Y := div_lt_div_of_pos_right hsmall hY0
      linarith

/-- (G1, upper bound) Dirichlet (Real.exists_int_int_abs_mul_sub_le) with n = floor(sqrt Y):
some nonzero vector has Q <= 2/Y. -/
theorem dirichlet {Y : ℝ} (hY : 1 ≤ Y) (a : ℝ) : ∃ u : ℤ × ℤ, u ≠ (0, 0) ∧ Q Y a u ≤ 2 / Y := by
  have hY0 : 0 < Y := by linarith
  set n : ℕ := ⌊Real.sqrt Y⌋₊ with hn
  have hs1 : 1 ≤ Real.sqrt Y := by rw [Real.one_le_sqrt]; exact hY
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.le_floor (by exact_mod_cast hs1)
  have hnle : (n : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg Y)
  have hnlt : Real.sqrt Y < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le a (n := n) (by omega)
  refine ⟨(k, -j), ?_, ?_⟩
  · intro h; have := congrArg Prod.fst h; simp at this; omega
  · have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hkY : (k : ℝ) ^ 2 ≤ Y := by
      have : (k : ℝ) ≤ Real.sqrt Y := le_trans hkn' hnle
      nlinarith
    have hn1r : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hYn : Y < ((n : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg Y]
    have hfrac : ((-j : ℤ) : ℝ) + (k : ℝ) * a = (k : ℝ) * a - j := by push_cast; ring
    have h2 : (((-j : ℤ) : ℝ) + (k : ℝ) * a) ^ 2 ≤ 1 / Y := by
      rw [hfrac]
      have habs : |(k : ℝ) * a - j| ≤ 1 / ((n : ℝ) + 1) := hjk
      have hsq' : ((k : ℝ) * a - j) ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 / Y := by
        rw [div_pow, one_pow]; exact one_div_le_one_div_of_le hY0 hYn.le
      linarith
    have h1 : ((k : ℝ) / Y) ^ 2 ≤ 1 / Y := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hY0]; nlinarith
    show ((k : ℝ) / Y) ^ 2 + (((-j : ℤ) : ℝ) + (k : ℝ) * a) ^ 2 ≤ 2 / Y
    have : (2 : ℝ) / Y = 1 / Y + 1 / Y := by ring
    linarith

/-- An attained minimum of Q over nonzero integer pairs. -/
theorem exists_min {Y : ℝ} (hY : 0 < Y) (a : ℝ) :
    ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ ∀ u : ℤ × ℤ, u ≠ (0, 0) → Q Y a v ≤ Q Y a u := by
  set N : ℤ := ⌈Y⌉ with hN
  set M : ℤ := ⌈1 + Y * |a|⌉ with hM
  have hN0 : (0 : ℤ) ≤ N := by
    rw [hN]; exact Int.ceil_nonneg hY.le
  have hM1 : (1 : ℤ) ≤ M := by
    rw [hM]; apply Int.le_ceil_iff.mpr; push_cast; nlinarith [abs_nonneg a]
  let S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-M) M)).filter (fun v => v ≠ (0, 0) ∧ Q Y a v ≤ 1)
  have hbox : ∀ u : ℤ × ℤ, u ≠ (0, 0) → Q Y a u ≤ 1 → u ∈ S := by
    intro u hu hQ
    have hA : |(u.1 : ℝ) / Y| ≤ 1 := by
      have : ((u.1 : ℝ) / Y) ^ 2 ≤ 1 := by
        unfold Q at hQ; nlinarith [sq_nonneg ((u.2 : ℝ) + (u.1 : ℝ) * a)]
      exact (sq_le_one_iff_abs_le_one _).mp this
    have hB : |(u.2 : ℝ) + (u.1 : ℝ) * a| ≤ 1 := by
      have : ((u.2 : ℝ) + (u.1 : ℝ) * a) ^ 2 ≤ 1 := by
        unfold Q at hQ; nlinarith [sq_nonneg ((u.1 : ℝ) / Y)]
      exact (sq_le_one_iff_abs_le_one _).mp this
    rw [abs_div, abs_of_pos hY, div_le_one hY] at hA
    have hNr : Y ≤ (N : ℝ) := Int.le_ceil Y
    have hMr : 1 + Y * |a| ≤ (M : ℝ) := Int.le_ceil _
    have h2 : |(u.2 : ℝ)| ≤ 1 + Y * |a| := by
      have e : (u.2 : ℝ) = ((u.2 : ℝ) + (u.1 : ℝ) * a) - (u.1 : ℝ) * a := by ring
      have t1 : |(u.2 : ℝ)| ≤ |(u.2 : ℝ) + (u.1 : ℝ) * a| + |(u.1 : ℝ) * a| := by
        conv_lhs => rw [e]
        exact abs_sub _ _
      have t2 : |(u.1 : ℝ) * a| ≤ Y * |a| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA (abs_nonneg a)
      linarith
    have hu1 : |u.1| ≤ N := by
      have : (|u.1| : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hu2 : |u.2| ≤ M := by
      have : (|u.2| : ℝ) ≤ (M : ℝ) := by push_cast; linarith
      exact_mod_cast this
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨abs_le.mp hu1, abs_le.mp hu2⟩, hu, hQ⟩
  have h01 : ((0 : ℤ), (1 : ℤ)) ∈ S := by
    apply hbox
    · intro h; have := congrArg Prod.snd h; simp at this
    · unfold Q; simp
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image (Q Y a) ⟨_, h01⟩
  have hvS' := (Finset.mem_filter.mp hvS).2
  refine ⟨v, hvS'.1, fun u hu => ?_⟩
  by_cases hQ : Q Y a u ≤ 1
  · exact hvmin u (hbox u hu hQ)
  · push Not at hQ; linarith [hvS'.2]

/-- A Q-minimal nonzero vector is primitive. -/
theorem min_primitive {Y : ℝ} (hY : 0 < Y) (a : ℝ) {v : ℤ × ℤ} (hv : v ≠ (0, 0))
    (hmin : ∀ u : ℤ × ℤ, u ≠ (0, 0) → Q Y a v ≤ Q Y a u) : Int.gcd v.1 v.2 = 1 := by
  set g : ℕ := Int.gcd v.1 v.2 with hg
  have hg0 : g ≠ 0 := by
    intro h; rw [hg, Int.gcd_eq_zero_iff] at h; exact hv (Prod.ext h.1 h.2)
  obtain ⟨l', hl'⟩ : (g : ℤ) ∣ v.1 := Int.gcd_dvd_left ..
  obtain ⟨h', hh'⟩ : (g : ℤ) ∣ v.2 := Int.gcd_dvd_right ..
  have hu : ((l', h') : ℤ × ℤ) ≠ (0, 0) := by
    intro h
    have e1 : l' = 0 := congrArg Prod.fst h
    have e2 : h' = 0 := congrArg Prod.snd h
    apply hv; refine Prod.ext ?_ ?_
    · simp [hl', e1]
    · simp [hh', e2]
  have hQ : Q Y a v = (g : ℝ) ^ 2 * Q Y a (l', h') := by
    unfold Q; rw [hl', hh']; push_cast; ring
  have hle := hmin _ hu
  have hpos := Q_pos hY a hu
  have hg1 : (g : ℝ) ^ 2 ≤ 1 := by
    rw [hQ] at hle; nlinarith
  have hgr : (g : ℝ) ≤ 1 := by nlinarith [show (0 : ℝ) ≤ g from Nat.cast_nonneg g]
  have : g ≤ 1 := by exact_mod_cast hgr
  omega

end L2

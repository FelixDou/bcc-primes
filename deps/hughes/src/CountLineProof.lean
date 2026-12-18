import B2Pieces

/-!
The counting core of `B2Pieces.CountLine` (n42), in the coordinates
`(ℓ, h)` of COUNT_PROOF.md: a finite set `V` of integer pairs whose images
`T v = (v.1/Y, v.2 + v.1 α)` lie in `K = [-Ct, Ct] × [1/16, 16]`, whose pairwise determinants are
divisible by `p`, and such that every nonzero integer pair has `‖T x‖_∞ ≥ Y^{-0.8}`, has at most
`8 (Ct+16)² Y/p + 2 (Ct+16) Y^{0.8} + 1` elements.

The argument is COUNT_PROOF.md's line count with the sublattice replaced by the difference set of `V`:
`u` is a difference `v - v'` of two distinct elements of `V` with `‖T u‖_∞ = μ` least among all such
differences. Every `v ∈ V` has `p ∣ det(u, v)` and `|det(u, v)| ≤ μ (Ct+16) Y`, so `det(u,v)/p` takes at
most `2 μ (Ct+16) Y/p + 1` values. Two distinct elements with the same `det(u, ·)` differ by a vector
parallel to `u`, whose `T`-image has sup norm `≥ μ` attained in the coordinate where `T u` attains
its sup norm; so in that coordinate their images are `μ`-separated inside an interval of length
`≤ 2 (Ct+16)`. The map `v ↦ (det(u,v)/p, ⌊c(v)/μ⌋₊)` is therefore injective.
-/

namespace CountLineProof

open Count

theorem det_sub_left (a b v : Vec) : det (a - b) v = det a v - det b v := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

theorem det_sub_right (u a b : Vec) : det u (a - b) = det u a - det u b := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

/-- Two nonnegative reals with the same natural floor differ by less than one. -/
theorem abs_sub_lt_one_of_floor_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ⌊a⌋₊ = ⌊b⌋₊) :
    |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- The basic identity `u.1 (d.2 + d.1 α) = d.1 (u.2 + u.1 α)` when `det u d = 0`. -/
theorem par_key (α : ℝ) (u d : Vec) (hdet : det u d = 0) :
    |(u.1 : ℝ)| * |(d.2 : ℝ) + d.1 * α| = |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| := by
  have hd : (u.1 : ℝ) * d.2 = u.2 * d.1 := by
    have h0 : ((det u d : ℤ) : ℝ) = 0 := by rw [hdet]; simp
    simp only [det, Int.cast_sub, Int.cast_mul] at h0
    linarith
  have key : (u.1 : ℝ) * ((d.2 : ℝ) + d.1 * α) = (d.1 : ℝ) * ((u.2 : ℝ) + u.1 * α) := by
    linear_combination hd
  rw [← abs_mul, ← abs_mul, key]

/-- If `T u` attains its sup norm in the first coordinate and `det u d = 0`, so does `T d`. -/
theorem par1 (Y α : ℝ) (hY : 0 < Y) (u d : Vec)
    (hu : |(u.2 : ℝ) + u.1 * α| ≤ |(u.1 : ℝ)| / Y) (hu0 : 0 < |(u.1 : ℝ)| / Y)
    (hdet : det u d = 0) :
    |(d.2 : ℝ) + d.1 * α| ≤ |(d.1 : ℝ)| / Y := by
  have hu1 : 0 < |(u.1 : ℝ)| := by
    have h := (lt_div_iff₀ hY).mp hu0
    linarith
  have e1 := par_key α u d hdet
  have e2 : |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| ≤ |(d.1 : ℝ)| * (|(u.1 : ℝ)| / Y) :=
    mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have e3 : |(u.1 : ℝ)| * |(d.2 : ℝ) + d.1 * α| ≤ |(u.1 : ℝ)| * (|(d.1 : ℝ)| / Y) := by
    rw [e1]
    calc |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| ≤ |(d.1 : ℝ)| * (|(u.1 : ℝ)| / Y) := e2
      _ = |(u.1 : ℝ)| * (|(d.1 : ℝ)| / Y) := by ring
  exact le_of_mul_le_mul_left e3 hu1

/-- If `T u` attains its sup norm in the second coordinate and `det u d = 0`, so does `T d`. -/
theorem par2 (Y α : ℝ) (hY : 0 < Y) (u d : Vec)
    (hu : |(u.1 : ℝ)| / Y ≤ |(u.2 : ℝ) + u.1 * α|) (hu0 : 0 < |(u.2 : ℝ) + u.1 * α|)
    (hdet : det u d = 0) :
    |(d.1 : ℝ)| / Y ≤ |(d.2 : ℝ) + d.1 * α| := by
  have e1 := par_key α u d hdet
  have hu' : |(u.1 : ℝ)| ≤ Y * |(u.2 : ℝ) + u.1 * α| := by
    rw [div_le_iff₀ hY] at hu; linarith
  have e3 : |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| ≤
      (Y * |(d.2 : ℝ) + d.1 * α|) * |(u.2 : ℝ) + u.1 * α| := by
    calc |(d.1 : ℝ)| * |(u.2 : ℝ) + u.1 * α| = |(u.1 : ℝ)| * |(d.2 : ℝ) + d.1 * α| := e1.symm
      _ ≤ (Y * |(u.2 : ℝ) + u.1 * α|) * |(d.2 : ℝ) + d.1 * α| :=
          mul_le_mul_of_nonneg_right hu' (abs_nonneg _)
      _ = (Y * |(d.2 : ℝ) + d.1 * α|) * |(u.2 : ℝ) + u.1 * α| := by ring
  have e4 : |(d.1 : ℝ)| ≤ Y * |(d.2 : ℝ) + d.1 * α| := le_of_mul_le_mul_right e3 hu0
  rw [div_le_iff₀ hY]; linarith

/-- The injection count: values `det(u,v)/p` in `[-B/p, B/p]` and `μ`-separated coordinates
in `[0, L]` on each fibre give `#V ≤ (2 B/p + 1)(L/μ + 1)`. -/
theorem inj_count (V : Finset Vec) (u : Vec) (c : Vec → ℝ) (p : ℕ) (hp : 0 < p) (B L μ : ℝ)
    (hμ : 0 < μ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hc : ∀ v ∈ V, 0 ≤ c v ∧ c v ≤ L)
    (hdvd : ∀ v ∈ V, (p : ℤ) ∣ det u v)
    (hdb : ∀ v ∈ V, |((det u v : ℤ) : ℝ)| ≤ B)
    (hsep : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → det u (v - v') = 0 → μ ≤ |c v - c v'|) :
    (V.card : ℝ) ≤ (2 * (B / p) + 1) * (L / μ + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set M : ℤ := ⌊B / p⌋ with hM
  set K : ℕ := ⌊L / μ⌋₊ with hK
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (div_nonneg hB hp0.le)
  let g : Vec → ℤ × ℕ := fun v => (det u v / (p : ℤ), ⌊c v / μ⌋₊)
  have hmaps : Set.MapsTo g (V : Set Vec) ((Finset.Icc (-M) M ×ˢ Finset.range (K + 1) :
      Finset (ℤ × ℕ)) : Set (ℤ × ℕ)) := by
    intro v hv
    have hv' : v ∈ V := hv
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc,
      Finset.coe_range, Set.mem_Iio, g]
    obtain ⟨q, hq⟩ := hdvd v hv'
    have hqd : det u v / (p : ℤ) = q := by
      rw [hq]; exact Int.mul_ediv_cancel_left q (by exact_mod_cast hp.ne')
    have hqb : |(q : ℝ)| ≤ B / p := by
      have h1 := hdb v hv'
      rw [hq, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hp0] at h1
      rw [le_div_iff₀ hp0]; linarith
    have hqb' := abs_le.mp hqb
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hqd]
      have : -q ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · rw [hqd]; exact Int.le_floor.mpr hqb'.2
    · have h1 : ⌊c v / μ⌋₊ ≤ K :=
        Nat.floor_le_floor (div_le_div_of_nonneg_right (hc v hv').2 hμ.le)
      omega
  have hinj : Set.InjOn g (V : Set Vec) := by
    intro v hv v' hv' hgv
    have hv1 : v ∈ V := hv
    have hv2 : v' ∈ V := hv'
    simp only [g, Prod.mk.injEq] at hgv
    obtain ⟨hq, hfl⟩ := hgv
    by_contra hne
    have hdet : det u (v - v') = 0 := by
      rw [det_sub_right]
      have e1 := Int.ediv_mul_cancel (hdvd v hv1)
      have e2 := Int.ediv_mul_cancel (hdvd v' hv2)
      rw [← e1, ← e2, hq]; ring
    have hs := hsep v hv1 v' hv2 hne hdet
    have hlt := abs_sub_lt_one_of_floor_eq (div_nonneg (hc v hv1).1 hμ.le)
      (div_nonneg (hc v' hv2).1 hμ.le) hfl
    rw [← sub_div, abs_div, abs_of_pos hμ, div_lt_one hμ] at hlt
    linarith
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_product, Int.card_Icc, Finset.card_range] at hcard
  have hcR : (V.card : ℝ) ≤ ((M + 1 - -M).toNat : ℝ) * ((K : ℝ) + 1) := by
    exact_mod_cast hcard
  have htn : (((M + 1 - -M).toNat : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
    have h : (((M + 1 - -M).toNat : ℕ) : ℤ) = 2 * M + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have h2 : ((((M + 1 - -M).toNat : ℕ) : ℤ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by rw [h]
    push_cast at h2
    exact h2
  rw [htn] at hcR
  have hMle : (M : ℝ) ≤ B / p := Int.floor_le _
  have hKle : (K : ℝ) ≤ L / μ := Nat.floor_le (div_nonneg hL hμ.le)
  have hM0' : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  calc (V.card : ℝ) ≤ (2 * (M : ℝ) + 1) * ((K : ℝ) + 1) := hcR
    _ ≤ (2 * (B / p) + 1) * (L / μ + 1) := by
        apply mul_le_mul <;> linarith

/-- The core count (COUNT_PROOF.md (1)) in the coordinates `v = (ℓ, h)`. -/
theorem core (Y Ct α : ℝ) (p : ℕ) (V : Finset Vec) (hY : 0 < Y) (hCt : 0 ≤ Ct) (hp : 0 < p)
    (ha : ∀ v ∈ V, |(v.1 : ℝ)| ≤ Ct * Y ∧ (1 : ℝ) / 16 ≤ (v.2 : ℝ) + v.1 * α ∧
      (v.2 : ℝ) + v.1 * α ≤ 16)
    (hb : ∀ v ∈ V, ∀ v' ∈ V, (p : ℤ) ∣ det v v')
    (hc : ∀ x : Vec, x ≠ 0 → Y ^ (-0.8 : ℝ) ≤ max (|(x.1 : ℝ)| / Y) |(x.2 : ℝ) + x.1 * α|) :
    (V.card : ℝ) ≤ 8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hY8 : 0 < Y ^ (0.8 : ℝ) := Real.rpow_pos_of_pos hY _
  by_cases hV : V.card ≤ 1
  · have h1 : (V.card : ℝ) ≤ 1 := by exact_mod_cast hV
    have h2 : 0 ≤ 8 * (Ct + 16) ^ 2 * Y / p := by positivity
    have h3 : 0 ≤ 2 * (Ct + 16) * Y ^ (0.8 : ℝ) := by positivity
    linarith
  push Not at hV
  obtain ⟨a0, ha0, b0, hb0, hab0⟩ := Finset.one_lt_card.mp hV
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Ct + 16 := ⟨_, rfl⟩
  rw [← hR]
  have hR16 : 16 ≤ R := by linarith
  -- the difference set and a difference of least sup norm
  set Dif : Finset Vec :=
    ((V ×ˢ V).filter (fun q => q.1 ≠ q.2)).image (fun q => q.1 - q.2) with hDif
  have memDif : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → v - v' ∈ Dif := by
    intro v hv v' hv' hne
    exact Finset.mem_image.mpr
      ⟨(v, v'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hv'⟩, hne⟩, rfl⟩
  have hDne : Dif.Nonempty := ⟨a0 - b0, memDif a0 ha0 b0 hb0 hab0⟩
  obtain ⟨u, huD, humin⟩ := Finset.exists_min_image Dif
    (fun x : Vec => max (|(x.1 : ℝ)| / Y) |(x.2 : ℝ) + x.1 * α|) hDne
  obtain ⟨⟨a, b⟩, hab, hu⟩ := Finset.mem_image.mp huD
  simp only [Finset.mem_filter, Finset.mem_product] at hab
  obtain ⟨⟨ha', hb'⟩, hne⟩ := hab
  simp only at hu hne
  subst hu
  set μ : ℝ := max (|((a - b).1 : ℝ)| / Y) |((a - b).2 : ℝ) + (a - b).1 * α| with hμ
  have hu0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hμlow : Y ^ (-0.8 : ℝ) ≤ μ := hc _ hu0
  have hμpos : 0 < μ := lt_of_lt_of_le (Real.rpow_pos_of_pos hY _) hμlow
  have hmin : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' →
      μ ≤ max (|((v - v').1 : ℝ)| / Y) |((v - v').2 : ℝ) + (v - v').1 * α| :=
    fun v hv v' hv' hvv => humin _ (memDif v hv v' hv' hvv)
  obtain ⟨haa1, haa2, haa3⟩ := ha a ha'
  obtain ⟨hbb1, hbb2, hbb3⟩ := ha b hb'
  have hμup : μ ≤ 2 * R := by
    have e1 : |((a - b).1 : ℝ)| / Y ≤ 2 * R := by
      rw [div_le_iff₀ hY]
      have : ((a - b).1 : ℝ) = (a.1 : ℝ) - b.1 := by simp [Prod.fst_sub]
      rw [this]
      have h1 := abs_le.mp haa1
      have h2 := abs_le.mp hbb1
      have h3 : Ct * Y ≤ R * Y := mul_le_mul_of_nonneg_right (by linarith) hY.le
      rw [abs_le]; constructor <;> linarith
    have e2 : |((a - b).2 : ℝ) + (a - b).1 * α| ≤ 2 * R := by
      have : ((a - b).2 : ℝ) + (a - b).1 * α = ((a.2 : ℝ) + a.1 * α) - ((b.2 : ℝ) + b.1 * α) := by
        simp [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, abs_le]; constructor <;> linarith
    exact max_le e1 e2
  -- every element of V lies on a line `det(u, ·) ∈ pℤ` with `|det(u, ·)| ≤ μ R Y`
  have hdvd : ∀ v ∈ V, (p : ℤ) ∣ det (a - b) v := by
    intro v hv
    rw [det_sub_left]
    exact dvd_sub (hb a ha' v hv) (hb b hb' v hv)
  have hdetbd : ∀ v ∈ V, |((det (a - b) v : ℤ) : ℝ)| ≤ μ * R * Y := by
    intro v hv
    obtain ⟨hv1, hv2, hv3⟩ := ha v hv
    have hu1 : |((a - b).1 : ℝ)| / Y ≤ μ := le_max_left _ _
    have hu2 : |((a - b).2 : ℝ) + (a - b).1 * α| ≤ μ := le_max_right _ _
    have hid : ((det (a - b) v : ℤ) : ℝ) = Y * (((a - b).1 : ℝ) / Y * ((v.2 : ℝ) + v.1 * α) -
        (((a - b).2 : ℝ) + (a - b).1 * α) * ((v.1 : ℝ) / Y)) := by
      simp only [det, Int.cast_sub, Int.cast_mul]
      field_simp
      ring
    have hb2 : |(v.2 : ℝ) + v.1 * α| ≤ 16 := by rw [abs_le]; constructor <;> linarith
    have hb1 : |(v.1 : ℝ)| / Y ≤ Ct := by rw [div_le_iff₀ hY]; linarith
    have hin : |((a - b).1 : ℝ) / Y * ((v.2 : ℝ) + v.1 * α) -
        (((a - b).2 : ℝ) + (a - b).1 * α) * ((v.1 : ℝ) / Y)| ≤ μ * R := by
      calc _ ≤ |((a - b).1 : ℝ) / Y * ((v.2 : ℝ) + v.1 * α)| +
            |(((a - b).2 : ℝ) + (a - b).1 * α) * ((v.1 : ℝ) / Y)| := abs_sub _ _
        _ = (|((a - b).1 : ℝ)| / Y) * |(v.2 : ℝ) + v.1 * α| +
            |((a - b).2 : ℝ) + (a - b).1 * α| * (|(v.1 : ℝ)| / Y) := by
            rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hY]
        _ ≤ μ * 16 + μ * Ct := by
            apply add_le_add
            · exact mul_le_mul hu1 hb2 (abs_nonneg _) hμpos.le
            · exact mul_le_mul hu2 hb1 (by positivity) hμpos.le
        _ = μ * R := by rw [hR]; ring
    rw [hid, abs_mul, abs_of_pos hY]
    calc Y * _ ≤ Y * (μ * R) := mul_le_mul_of_nonneg_left hin hY.le
      _ = μ * R * Y := by ring
  have hB : 0 ≤ μ * R * Y := by positivity
  have hL : (0 : ℝ) ≤ 2 * R := by linarith
  -- the injection, in the coordinate where `T u` attains its sup norm
  have hcount : (V.card : ℝ) ≤ (2 * (μ * R * Y / p) + 1) * (2 * R / μ + 1) := by
    by_cases hcase : |((a - b).2 : ℝ) + (a - b).1 * α| ≤ |((a - b).1 : ℝ)| / Y
    · have hμeq : μ = |((a - b).1 : ℝ)| / Y := max_eq_left hcase
      refine inj_count V (a - b) (fun v => (v.1 : ℝ) / Y + Ct) p hp (μ * R * Y) (2 * R) μ
        hμpos hB hL ?_ hdvd hdetbd ?_
      · intro v hv
        obtain ⟨hv1, -, -⟩ := ha v hv
        have h1 := abs_le.mp hv1
        have h2 : -Ct ≤ (v.1 : ℝ) / Y := by rw [le_div_iff₀ hY]; linarith
        have h3 : (v.1 : ℝ) / Y ≤ Ct := by rw [div_le_iff₀ hY]; linarith
        constructor <;> linarith
      · intro v hv v' hv' hvv hdet
        have hm := hmin v hv v' hv' hvv
        have hp1 := par1 Y α hY (a - b) (v - v') hcase (hμeq ▸ hμpos) hdet
        rw [max_eq_left hp1] at hm
        have : (v.1 : ℝ) / Y + Ct - ((v'.1 : ℝ) / Y + Ct) = ((v - v').1 : ℝ) / Y := by
          simp only [Prod.fst_sub, Int.cast_sub]; ring
        rw [this, abs_div, abs_of_pos hY]
        exact hm
    · push Not at hcase
      have hμeq : μ = |((a - b).2 : ℝ) + (a - b).1 * α| := max_eq_right hcase.le
      refine inj_count V (a - b) (fun v => (v.2 : ℝ) + v.1 * α - 1 / 16) p hp (μ * R * Y) (2 * R) μ
        hμpos hB hL ?_ hdvd hdetbd ?_
      · intro v hv
        obtain ⟨-, hv2, hv3⟩ := ha v hv
        constructor <;> linarith
      · intro v hv v' hv' hvv hdet
        have hm := hmin v hv v' hv' hvv
        have hp2 := par2 Y α hY (a - b) (v - v') hcase.le (hμeq ▸ hμpos) hdet
        rw [max_eq_right hp2] at hm
        have : (v.2 : ℝ) + v.1 * α - 1 / 16 - ((v'.2 : ℝ) + v'.1 * α - 1 / 16) =
            ((v - v').2 : ℝ) + (v - v').1 * α := by
          simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
        rw [this]
        exact hm
  -- final arithmetic: (2μRY/p + 1)(2R/μ + 1) ≤ 8R²Y/p + 2RY^{0.8} + 1
  have e1 : (2 * (μ * R * Y / p) + 1) * (2 * R / μ + 1) =
      4 * R ^ 2 * Y / p + 2 * (μ * R * Y / p) + 2 * R / μ + 1 := by
    field_simp
    ring
  have e2 : 2 * (μ * R * Y / p) ≤ 4 * R ^ 2 * Y / p := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hp0]
    have : 0 ≤ R * Y := by positivity
    nlinarith
  have e3 : 2 * R / μ ≤ 2 * R * Y ^ (0.8 : ℝ) := by
    have hinv : μ⁻¹ ≤ Y ^ (0.8 : ℝ) := by
      have h := hμlow
      rw [Real.rpow_neg hY.le] at h
      exact inv_le_of_inv_le₀ hY8 h
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by linarith)
  have e4 : 4 * R ^ 2 * Y / p + 4 * R ^ 2 * Y / p = 8 * R ^ 2 * Y / p := by ring
  linarith

end CountLineProof


/-!
Proof of the frozen `B2Pieces.CountLine` (n42), the paper line 810's count,
following COUNT_PROOF.md. A counted `z` is sent to `(ℓ, h) = (det(z_*, z)/D, det(z, w))`, where `w` is
the chosen companion (`det(z_*, w) = 1`). Then `z = h z_* + ℓ D w` (so the map is injective),
`τ(z)/τ(z_*) = h + ℓ D r_z` (so the image lies in `K`), `det(z, z') = -D det((ℓ,h), (ℓ',h'))` (so equal
lines mod `p` and `p ∤ D` make the pairwise determinants divisible by `p`), and the fixed-`D` clause of
the first test gives `‖T x‖_∞ ≥ Y^{-0.8}` for every nonzero integer pair. `CountLineProof.core` counts.
-/

namespace CountLineProof

open Reg Count Dirty

/-- Two vectors on the same line of `P^1(F_p)` (in the `lineP` chart) have determinant divisible by `p`. -/
theorem dvd_det_of_lineP_eq (p : ℕ) (hp : p.Prime) (z z' : Vec) (h : lineP p z = lineP p z') :
    (p : ℤ) ∣ det z z' := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold lineP at h
  simp only [det, Int.cast_sub, Int.cast_mul]
  by_cases h1 : ((z.2 : ℤ) : ZMod p) = 0 <;> by_cases h2 : ((z'.2 : ℤ) : ZMod p) = 0
  · rw [h1, h2]; ring
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
    have h' := h
    field_simp at h'
    linear_combination h'

/-- Cramer's rule for a determinant-one pair `(z_*, w)`: `z = det(z,w) z_* + det(z_*,z) w`. -/
theorem cramer (zs w z : Vec) (h : det zs w = 1) :
    z = (det z w * zs.1 + det zs z * w.1, det z w * zs.2 + det zs z * w.2) := by
  simp only [det] at h
  ext
  · simp only [det]; linear_combination (-z.1) * h
  · simp only [det]; linear_combination (-z.2) * h

/-- The count, for any finite set `S` whose elements satisfy the counted conditions. -/
theorem count_le (X : Data) (zs : X.Zz.Pos) (Dd p : ℕ) (Y Ct : ℝ) (lam : Option (ZMod p))
    (S : Finset Vec) (hY : 1 ≤ Y) (hCt : 0 ≤ Ct) (hp : p.Prime) (hpD : ¬ p ∣ Dd)
    (hT : ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ Y ^ (0.2 : ℝ) →
      Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs))
    (hS : ∀ z ∈ S, z ∈ X.Zz.points ∧ (Dd : ℤ) ∣ det zs.1 z ∧
      |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ Ct * Y ∧ lineP p z = lam) :
    (S.card : ℝ) ≤ 8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1 := by
  have hY0 : 0 < Y := by linarith
  set w : Vec := w_z X.W zs with hw
  have hdet1 : det zs.1 w = 1 := X.W.det_one zs
  have hdet1R : ((zs.1.1 : ℤ) : ℝ) * (w.2 : ℝ) - (zs.1.2 : ℝ) * (w.1 : ℝ) = 1 := by
    have h := congrArg (fun t : ℤ => (t : ℝ)) hdet1
    simp only [det, Int.cast_sub, Int.cast_mul, Int.cast_one] at h
    exact h
  set r : ℝ := r_z X.W zs with hr
  have hr' : r = tau X.ρ w / tau X.ρ zs.1 := rfl
  have htau0 : (1 : ℝ) / 16 ≤ tau X.ρ zs.1 := by
    have h := (X.Zz.ratio_bounds e1 X.Zz.root_mem zs.1 zs.2).1
    have he : tau X.ρ e1 = 1 := by simp [tau, e1]
    rwa [he, div_one] at h
  have htaupos : 0 < tau X.ρ zs.1 := by linarith
  -- injectivity of `z ↦ (det(z_*,z)/D, det(z,w))` on `S`
  have hinj : Set.InjOn (fun z : Vec => (det zs.1 z / (Dd : ℤ), det z w)) (S : Set Vec) := by
    intro z hz z' hz' h
    have hz1 : z ∈ S := hz
    have hz2 : z' ∈ S := hz'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : det zs.1 z = det zs.1 z' := by
      rw [← Int.ediv_mul_cancel (hS z hz1).2.1, ← Int.ediv_mul_cancel (hS z' hz2).2.1, h1]
    rw [cramer zs.1 w z hdet1, cramer zs.1 w z' hdet1, h2, h3]
  rw [← Finset.card_image_of_injOn hinj]
  apply CountLineProof.core Y Ct ((Dd : ℝ) * r) p _ hY0 hCt hp.pos
  · -- the image lies in `K`
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hzP, hzD, hzC, -⟩ := hS z hz
    refine ⟨hzC, ?_⟩
    have hm : ((det zs.1 z / Dd : ℤ) : ℝ) * (Dd : ℝ) = ((det zs.1 z : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel hzD
    have htz : tau X.ρ z = ((det z w : ℤ) : ℝ) * tau X.ρ zs.1 +
        ((det zs.1 z : ℤ) : ℝ) * tau X.ρ w := by
      simp only [tau, det, Int.cast_sub, Int.cast_mul]
      linear_combination (-(z.1 : ℝ) + X.ρ * (z.2 : ℝ)) * hdet1R
    have hkey : ((det z w : ℤ) : ℝ) + ((det zs.1 z / Dd : ℤ) : ℝ) * ((Dd : ℝ) * r) =
        tau X.ρ z / tau X.ρ zs.1 := by
      rw [hr', htz, ← hm]
      field_simp
    have hrat := X.Zz.ratio_bounds zs.1 zs.2 z hzP
    simp only
    rw [hkey]
    exact hrat
  · -- pairwise determinants are divisible by `p`
    intro v hv v' hv'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hv'
    obtain ⟨-, hzD, -, hzL⟩ := hS z hz
    obtain ⟨-, hz'D, -, hz'L⟩ := hS z' hz'
    have hpz : (p : ℤ) ∣ det z z' := dvd_det_of_lineP_eq p hp z z' (hzL.trans hz'L.symm)
    have hpl : det z z' = det zs.1 z' * det z w - det zs.1 z * det z' w := by
      have h := hdet1
      simp only [det] at h ⊢
      linear_combination (-(z.1 * z'.2 - z.2 * z'.1)) * h
    have hm := Int.ediv_mul_cancel hzD
    have hm' := Int.ediv_mul_cancel hz'D
    have hfac : (Dd : ℤ) * det (det zs.1 z / (Dd : ℤ), det z w) (det zs.1 z' / (Dd : ℤ), det z' w) =
        -(det z z') := by
      rw [hpl]
      simp only [det] at hm hm' ⊢
      linear_combination (z'.1 * w.2 - z'.2 * w.1) * hm - (z.1 * w.2 - z.2 * w.1) * hm'
    have hdiv : (p : ℤ) ∣ (Dd : ℤ) *
        det (det zs.1 z / (Dd : ℤ), det z w) (det zs.1 z' / (Dd : ℤ), det z' w) := by
      rw [hfac]; exact (dvd_neg).mpr hpz
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpi.dvd_or_dvd hdiv with h | h
    · exact absurd (Int.natCast_dvd_natCast.mp h) hpD
    · exact h
  · -- the first test bounds the sup norm of every nonzero lattice vector from below
    intro x hx
    have hY87 : Y ^ (-0.8 : ℝ) ≤ Y ^ (-0.7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    have hY8one : Y ^ (-0.8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := by
        intro h2; apply hx; exact Prod.ext hx1 h2
      have h1 : (1 : ℝ) ≤ |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)| := by
        rw [hx1, Int.cast_zero, zero_mul, add_zero, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hx2
      exact le_trans hY8one (le_trans h1 (le_max_right _ _))
    · have hn1 : 1 ≤ x.1.natAbs := Int.natAbs_pos.mpr hx1
      have hnR : ((x.1.natAbs : ℕ) : ℝ) = |(x.1 : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      by_cases hsmall : ((x.1.natAbs : ℕ) : ℝ) ≤ Y ^ (0.2 : ℝ)
      · have h1 := hT x.1.natAbs hn1 hsmall
        have h2 : dZ ((x.1.natAbs : ℝ) * Dd * r) ≤ |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)| := by
          unfold dZ
          rcases Int.natAbs_eq x.1 with h | h
          · have hc : (x.1 : ℝ) = ((x.1.natAbs : ℕ) : ℝ) := by
              rw [← Int.cast_natCast]; exact congrArg (fun t : ℤ => (t : ℝ)) h
            have := round_le ((x.1.natAbs : ℝ) * Dd * r) (-x.2)
            calc _ ≤ |(x.1.natAbs : ℝ) * Dd * r - ((-x.2 : ℤ) : ℝ)| := this
              _ = |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)| := by
                  rw [hc]; congr 1; push_cast; ring
          · have hc : (x.1 : ℝ) = -((x.1.natAbs : ℕ) : ℝ) := by
              rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg (fun t : ℤ => (t : ℝ)) h
            have := round_le ((x.1.natAbs : ℝ) * Dd * r) x.2
            calc _ ≤ |(x.1.natAbs : ℝ) * Dd * r - ((x.2 : ℤ) : ℝ)| := this
              _ = |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)| := by
                  rw [hc, ← abs_neg]; congr 1; ring
        have h3 := le_max_right (|(x.1 : ℝ)| / Y) |(x.2 : ℝ) + x.1 * ((Dd : ℝ) * r)|
        linarith
      · push Not at hsmall
        have e : Y ^ (-0.8 : ℝ) = Y ^ (0.2 : ℝ) / Y := by
          rw [show (-0.8 : ℝ) = 0.2 - 1 by norm_num, Real.rpow_sub hY0, Real.rpow_one]
        have h1 : Y ^ (-0.8 : ℝ) < |(x.1 : ℝ)| / Y := by
          rw [← hnR, e]; exact div_lt_div_of_pos_right hsmall hY0
        exact le_trans h1.le (le_max_left _ _)

/-- `B2Pieces.CountLine` (n42), as frozen in `B2Pieces.lean` (sha256 e012bd80...). -/
theorem main : B2Pieces.CountLine := by
  intro X zs Dd p Y Ct lam _hD hY hCt hp hpD hT
  exact count_le X zs Dd p Y Ct lam _ hY hCt hp hpD hT (fun z hz => Finset.mem_filter.mp hz)

end CountLineProof

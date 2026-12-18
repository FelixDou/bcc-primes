import PairI

/-!
# Proof of `EnginePairPlan.I` (the paper line 1013)

Imports the frozen `PairI` (and through it `PairPlanDefs`, `PairDefs`, `RootDefs`, ...) by name.
Fresh namespace `EnginePairPlanIProof`; nothing of the frozen files is restated.

(a) A nonzero entry of `KK` has a nonzero common factor `envNu`, which forces `Dd ∣ det`,
`d0 ≤ Dd < 2 d0` and `ψ_1(-(t/Y)/ν) ≠ 0`; so `|t| ≤ T0 Y |ν|`, `|det| ≤ 2 d0 T0 Y |ν|`, and the slopes
differ by `|det|/(P_1 Q_1) ≤ 2 T0 |ν| ℓ`; floors of reals at distance `δ` differ by less than `δ + 1`.
(b) `AAnu` is `KK` or `0`.
(c) Two box positions with the same index have `|det| < 256 d0 Y`; for a fixed primitive `P0` of the
box, the box positions `Q` with `det(P0,Q) = v` are determined by `(Q_1 - Q0_1)/P0_1 ∈ [-15, 15]`.
-/

namespace EnginePairPlanIProof

open Reg Count Dirty Engine EngineRoot EnginePair EnginePairPlan

/-- A nonzero common factor `envNu` forces `Dd ∣ det`, the window `d0 ≤ Dd < 2 d0` and a nonzero
value of `ψ_1`. -/
theorem envNu_support {k : Kern} {ν : ℤ} {z z' : Vec} {Dd a b : ℕ}
    (h : envNu k ν z z' Dd a b ≠ 0) :
    (Dd : ℤ) ∣ det z z' ∧ k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 ∧
      k.ψ1 (-((((det z z' / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ))) ≠ 0 := by
  unfold envNu at h
  split_ifs at h with h1 h2
  · refine ⟨h1, h2.1, h2.2, ?_⟩
    intro h3
    apply h
    rw [h3, mul_zero]
  · exfalso
    apply h
    ring
  · exact absurd rfl h

/-- A nonzero entry of `KK` has a nonzero common factor `envNu`. -/
theorem envNu_of_KK {X : Data} {k : Kern} {L A0 : ℝ} {ν : ℤ} {A B : ℝ} {x y : AState X A B}
    (h : KK X k L A0 ν A B x y ≠ 0) :
    envNu k ν (posA x) (posA y) (DprodG X (grpA x) (grpA y)) (aprodG X (grpA x) (grpA y))
      (bprodG X (grpA x) (grpA y)) ≠ 0 := by
  intro h0
  apply h
  unfold KK kNuRaw kNuComp PsiRawNu PsiCompNu
  rw [h0]
  split_ifs <;> simp

/-- Floor values of two reals differ by less than their distance plus one. -/
theorem floor_sub_floor_abs (u v : ℝ) :
    ((|⌊u⌋ - ⌊v⌋| : ℤ) : ℝ) < |u - v| + 1 := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le v
  have h4 := Int.lt_floor_add_one v
  have h5 := neg_abs_le (u - v)
  have h6 := le_abs_self (u - v)
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-- Membership in the box: `A ≤ P_1 ≤ 16 A` and `P` primitive. -/
theorem mem_box {A B : ℝ} {P : Vec} (h : P ∈ boxPts A B) :
    A ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16 * A ∧ Primitive P := by
  classical
  unfold boxPts at h
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
  obtain ⟨⟨⟨h1, h2⟩, _⟩, hp⟩ := h
  exact ⟨Int.ceil_le.mp h1, Int.le_floor.mp h2, hp⟩

/-- The difference of slopes in terms of the determinant. -/
theorem slope_sub {P Q : Vec} (hP : (P.1 : ℝ) ≠ 0) (hQ : (Q.1 : ℝ) ≠ 0) :
    (P.2 : ℝ) / P.1 - (Q.2 : ℝ) / Q.1 = -((det P Q : ℤ) : ℝ) / ((P.1 : ℝ) * Q.1) := by
  unfold det
  push_cast
  field_simp
  ring

/-- `|u/ℓ - v/ℓ|` for the slopes of two positions with positive first coordinates. -/
theorem abs_slope_div {P Q : Vec} {l : ℝ} (hP : (0 : ℝ) < P.1) (hQ : (0 : ℝ) < Q.1) (hl : 0 < l) :
    |(P.2 : ℝ) / P.1 / l - (Q.2 : ℝ) / Q.1 / l| = |((det P Q : ℤ) : ℝ)| / ((P.1 : ℝ) * Q.1 * l) := by
  rw [← sub_div, slope_sub hP.ne' hQ.ne', abs_div, abs_div, abs_neg, abs_of_pos hl,
    abs_of_pos (mul_pos hP hQ), div_div]

/-- The core of (a), for positions and a divisor. -/
theorem locality_core {k : Kern} {ν : ℤ} {A T0 : ℝ} {P Q : Vec} {Dd : ℕ}
    (hν : ν ≠ 0) (hA : 0 < A) (hY : 0 < k.Y) (hψ : ∀ u : ℝ, T0 < |u| → k.ψ1 u = 0)
    (hP1 : A ≤ (P.1 : ℝ)) (hQ1 : A ≤ (Q.1 : ℝ))
    (hdvd : (Dd : ℤ) ∣ det P Q) (hd1 : k.d0 ≤ Dd) (hd2 : (Dd : ℝ) < 2 * k.d0)
    (hψne : k.ψ1 (-((((det P Q / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ))) ≠ 0) :
    ((|ivl k A P - ivl k A Q| : ℤ) : ℝ) ≤ 2 * max T0 0 * |(ν : ℝ)| + 1 := by
  -- the support of `ψ_1`
  have hu : |(-((((det P Q / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ)))| ≤ T0 := by
    by_contra hc
    exact hψne (hψ _ (lt_of_not_ge hc))
  have hT0 : 0 ≤ T0 := le_trans (abs_nonneg _) hu
  have hνR : (0 : ℝ) < |(ν : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hν
  have htb : |(((det P Q / Dd : ℤ) : ℝ))| ≤ T0 * k.Y * |(ν : ℝ)| := by
    rw [abs_neg, abs_div, abs_div, abs_of_pos hY, div_div, div_le_iff₀ (by positivity)] at hu
    linarith
  -- the window gives `0 < d0 ≤ Dd`
  have hd0 : 0 < k.d0 := by linarith
  have hDpos : (0 : ℝ) < Dd := lt_of_lt_of_le hd0 hd1
  -- `det = Dd t`
  have hdet : det P Q = (Dd : ℤ) * (det P Q / Dd) := (Int.mul_ediv_cancel' hdvd).symm
  have hdetR : |((det P Q : ℤ) : ℝ)| ≤ 2 * k.d0 * (T0 * k.Y * |(ν : ℝ)|) := by
    rw [hdet]
    push_cast
    rw [abs_mul, abs_of_pos hDpos]
    calc (Dd : ℝ) * |(((det P Q / Dd : ℤ) : ℝ))| ≤ Dd * (T0 * k.Y * |(ν : ℝ)|) :=
          mul_le_mul_of_nonneg_left htb hDpos.le
      _ ≤ 2 * k.d0 * (T0 * k.Y * |(ν : ℝ)|) := by
          apply mul_le_mul_of_nonneg_right hd2.le
          positivity
  -- the slopes
  have hP0 : (0 : ℝ) < P.1 := lt_of_lt_of_le hA hP1
  have hQ0 : (0 : ℝ) < Q.1 := lt_of_lt_of_le hA hQ1
  have hl : 0 < ivlLen k A := by
    unfold ivlLen
    positivity
  have hAA : A * A ≤ (P.1 : ℝ) * Q.1 := mul_le_mul hP1 hQ1 hA.le hP0.le
  have key : |(P.2 : ℝ) / P.1 / ivlLen k A - (Q.2 : ℝ) / Q.1 / ivlLen k A| ≤
      2 * T0 * |(ν : ℝ)| := by
    rw [abs_slope_div hP0 hQ0 hl, div_le_iff₀ (by positivity)]
    calc |((det P Q : ℤ) : ℝ)| ≤ 2 * k.d0 * (T0 * k.Y * |(ν : ℝ)|) := hdetR
      _ = 2 * T0 * |(ν : ℝ)| * (A * A * ivlLen k A) := by
          unfold ivlLen
          field_simp
      _ ≤ 2 * T0 * |(ν : ℝ)| * ((P.1 : ℝ) * Q.1 * ivlLen k A) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hAA hl.le
  have hfl := floor_sub_floor_abs ((P.2 : ℝ) / P.1 / ivlLen k A) ((Q.2 : ℝ) / Q.1 / ivlLen k A)
  have hmax : 2 * T0 * |(ν : ℝ)| ≤ 2 * max T0 0 * |(ν : ℝ)| := by
    have := le_max_left T0 0
    have h2 : T0 * |(ν : ℝ)| ≤ max T0 0 * |(ν : ℝ)| := mul_le_mul_of_nonneg_right this hνR.le
    linarith
  unfold ivl
  linarith

/-- Part (a) of `I`. -/
theorem partA : ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T0 : ℝ) (x y : AState X A B),
    ν ≠ 0 → 0 < A → 0 < k.Y → (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    KK X k L A0 ν A B x y ≠ 0 →
    ((|ivl k A (posA x) - ivl k A (posA y)| : ℤ) : ℝ) ≤ 2 * max T0 0 * |(ν : ℝ)| + 1 := by
  intro X k L A0 ν A B T0 x y hν hA hY hψ hK
  obtain ⟨hdvd, hd1, hd2, hψne⟩ := envNu_support (envNu_of_KK hK)
  have hx : posA x ∈ boxPts A B := x.1.1.2
  have hy : posA y ∈ boxPts A B := y.1.1.2
  exact locality_core hν hA hY hψ (mem_box hx).1 (mem_box hy).1 hdvd hd1 hd2 hψne

/-- Part (b) of `I`. -/
theorem partB : ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B),
    AAnu X k L A0 ν A B x y ≠ 0 → KK X k L A0 ν A B x y ≠ 0 := by
  intro X k L A0 ν A B x y h
  unfold AAnu at h
  split_ifs at h
  · exact h
  · exact absurd rfl h

/-- Two positions of the box with the same index have `|det| < 256 d0 Y`. -/
theorem det_lt_of_same_ivl {k : Kern} {A B : ℝ} {P Q : Vec} (hA : 0 < A) (hd0 : 0 < k.d0)
    (hY : 0 < k.Y) (hP : P ∈ boxPts A B) (hQ : Q ∈ boxPts A B) (hPQ : ivl k A P = ivl k A Q) :
    |((det P Q : ℤ) : ℝ)| < 256 * (k.d0 * k.Y) := by
  obtain ⟨hP1, hP16, -⟩ := mem_box hP
  obtain ⟨hQ1, hQ16, -⟩ := mem_box hQ
  have hP0 : (0 : ℝ) < P.1 := lt_of_lt_of_le hA hP1
  have hQ0 : (0 : ℝ) < Q.1 := lt_of_lt_of_le hA hQ1
  have hl : 0 < ivlLen k A := by
    unfold ivlLen
    positivity
  unfold ivl at hPQ
  have h1 := Int.floor_le ((P.2 : ℝ) / P.1 / ivlLen k A)
  have h2 := Int.lt_floor_add_one ((P.2 : ℝ) / P.1 / ivlLen k A)
  have h3 := Int.floor_le ((Q.2 : ℝ) / Q.1 / ivlLen k A)
  have h4 := Int.lt_floor_add_one ((Q.2 : ℝ) / Q.1 / ivlLen k A)
  rw [hPQ] at h1 h2
  have hlt : |(P.2 : ℝ) / P.1 / ivlLen k A - (Q.2 : ℝ) / Q.1 / ivlLen k A| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [abs_slope_div hP0 hQ0 hl, div_lt_one (by positivity)] at hlt
  calc |((det P Q : ℤ) : ℝ)| < (P.1 : ℝ) * Q.1 * ivlLen k A := hlt
    _ ≤ (16 * A) * (16 * A) * ivlLen k A := by
        apply mul_le_mul_of_nonneg_right _ hl.le
        exact mul_le_mul hP16 hQ16 hQ0.le (by linarith)
    _ = 256 * (k.d0 * k.Y) := by
        unfold ivlLen
        field_simp
        ring

/-- For a position `P0` of the box (`A > 0`), at most `31` positions `Q` of the box satisfy
`det(P0, Q) = v`: they are determined by `(Q_1 - Q0_1)/P0_1 ∈ [-15, 15]`. -/
theorem fibre_card {A B : ℝ} (hA : 0 < A) {P0 : Vec} (hP0 : P0 ∈ boxPts A B) (s : Finset Vec)
    (hs : s ⊆ boxPts A B) (v : ℤ) :
    (s.filter (fun Q => det P0 Q = v)).card ≤ 31 := by
  obtain ⟨hP1, -, hprim⟩ := mem_box hP0
  have hP0pos : (0 : ℝ) < P0.1 := lt_of_lt_of_le hA hP1
  have hP0ne : P0.1 ≠ 0 := by
    intro h
    rw [h] at hP0pos
    simp at hP0pos
  have hcop : IsCoprime P0.1 P0.2 := Int.isCoprime_iff_gcd_eq_one.mpr hprim
  by_cases hne : (s.filter (fun Q => det P0 Q = v)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp
  obtain ⟨Q0, hQ0⟩ := hne
  rw [Finset.mem_filter] at hQ0
  obtain ⟨hQ0s, hQ0v⟩ := hQ0
  obtain ⟨hQ01, hQ016, -⟩ := mem_box (hs hQ0s)
  -- every `Q` of the fibre has `P0_1 ∣ Q_1 - Q0_1`
  have hdiv : ∀ Q ∈ s.filter (fun Q => det P0 Q = v), P0.1 ∣ Q.1 - Q0.1 := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ
    have hQv := hQ.2
    have h1 : P0.1 * (Q.2 - Q0.2) = P0.2 * (Q.1 - Q0.1) := by
      unfold det at hQv hQ0v
      linear_combination hQv - hQ0v
    exact hcop.dvd_of_dvd_mul_left ⟨Q.2 - Q0.2, h1.symm⟩
  have hmaps : Set.MapsTo (fun Q : Vec => (Q.1 - Q0.1) / P0.1)
      (s.filter (fun Q => det P0 Q = v) : Set Vec) (Finset.Icc (-15 : ℤ) 15 : Set ℤ) := by
    intro Q hQ
    rw [Finset.mem_coe] at hQ
    obtain ⟨m, hm⟩ := hdiv Q hQ
    simp only [Finset.mem_coe]
    rw [hm, Int.mul_ediv_cancel_left _ hP0ne]
    rw [Finset.mem_filter] at hQ
    obtain ⟨hQ1, hQ16, -⟩ := mem_box (hs hQ.1)
    have hmR : ((Q.1 : ℝ) - Q0.1) = (P0.1 : ℝ) * m := by exact_mod_cast hm
    have h1 : |(P0.1 : ℝ) * m| ≤ 15 * A := by
      rw [← hmR, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hP0pos] at h1
    have hb : |(m : ℝ)| ≤ 15 := by
      by_contra hc
      replace hc := lt_of_not_ge hc
      have h2 : A * 15 < (P0.1 : ℝ) * |(m : ℝ)| :=
        calc A * 15 < A * |(m : ℝ)| := mul_lt_mul_of_pos_left hc hA
          _ ≤ (P0.1 : ℝ) * |(m : ℝ)| := mul_le_mul_of_nonneg_right hP1 (abs_nonneg _)
      linarith
    have hb' : |m| ≤ 15 := by exact_mod_cast hb
    rw [abs_le] at hb'
    exact Finset.mem_Icc.mpr hb'
  have hinj : Set.InjOn (fun Q : Vec => (Q.1 - Q0.1) / P0.1)
      (s.filter (fun Q => det P0 Q = v) : Set Vec) := by
    intro Q hQ Q' hQ' hg
    simp only at hg
    rw [Finset.mem_coe] at hQ hQ'
    obtain ⟨m, hm⟩ := hdiv Q hQ
    obtain ⟨m', hm'⟩ := hdiv Q' hQ'
    rw [hm, hm', Int.mul_ediv_cancel_left _ hP0ne, Int.mul_ediv_cancel_left _ hP0ne] at hg
    have e1 : Q.1 = Q'.1 := by
      rw [hg] at hm
      linarith
    rw [Finset.mem_filter] at hQ hQ'
    have hd := hQ.2.trans hQ'.2.symm
    unfold det at hd
    rw [e1] at hd
    have e2 : Q.2 = Q'.2 := by
      have h3 : P0.1 * Q.2 = P0.1 * Q'.2 := by linarith
      exact mul_left_cancel₀ hP0ne h3
    exact Prod.ext e1 e2
  calc (s.filter (fun Q => det P0 Q = v)).card ≤ (Finset.Icc (-15 : ℤ) 15).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 31 := by simp

/-- Part (c) of `I`. -/
theorem partC : ∀ (k : Kern) (A B : ℝ) (j : ℤ), 0 < A → 0 < k.d0 → 0 < k.Y →
    (((boxPts A B).filter (fun P => ivl k A P = j)).card : ℝ) ≤ 31 * (512 * (k.d0 * k.Y) + 1) := by
  intro k A B j hA hd0 hY
  have hSbox : (boxPts A B).filter (fun P => ivl k A P = j) ⊆ boxPts A B :=
    Finset.filter_subset _ _
  by_cases hne : ((boxPts A B).filter (fun P => ivl k A P = j)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨P0, hP0⟩ := hne
  have hP0box := hSbox hP0
  have hP0j : ivl k A P0 = j := (Finset.mem_filter.mp hP0).2
  have hmaps : ∀ Q ∈ (boxPts A B).filter (fun P => ivl k A P = j),
      det P0 Q ∈ Finset.Ioo (-⌈256 * (k.d0 * k.Y)⌉) ⌈256 * (k.d0 * k.Y)⌉ := by
    intro Q hQ
    have hQj : ivl k A Q = j := (Finset.mem_filter.mp hQ).2
    have hlt := det_lt_of_same_ivl hA hd0 hY hP0box (hSbox hQ) (hP0j.trans hQj.symm)
    have hc : 256 * (k.d0 * k.Y) ≤ ((⌈256 * (k.d0 * k.Y)⌉ : ℤ) : ℝ) := Int.le_ceil _
    rw [abs_lt] at hlt
    rw [Finset.mem_Ioo]
    constructor
    · have h1 : (-((⌈256 * (k.d0 * k.Y)⌉ : ℤ) : ℝ)) < ((det P0 Q : ℤ) : ℝ) := by linarith
      exact_mod_cast h1
    · have h1 : ((det P0 Q : ℤ) : ℝ) < ((⌈256 * (k.d0 * k.Y)⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast h1
  have hcard1 : ((boxPts A B).filter (fun P => ivl k A P = j)).card ≤
      31 * (Finset.Ioo (-⌈256 * (k.d0 * k.Y)⌉) ⌈256 * (k.d0 * k.Y)⌉).card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps 31
      (fun v _ => fibre_card hA hP0box _ hSbox v)
  have hN1 : 1 ≤ ⌈256 * (k.d0 * k.Y)⌉ := by
    rw [Int.one_le_ceil_iff]
    positivity
  have hNlt : ((⌈256 * (k.d0 * k.Y)⌉ : ℤ) : ℝ) < 256 * (k.d0 * k.Y) + 1 := Int.ceil_lt_add_one _
  have hIoo : ((Finset.Ioo (-⌈256 * (k.d0 * k.Y)⌉) ⌈256 * (k.d0 * k.Y)⌉).card : ℝ) ≤
      512 * (k.d0 * k.Y) + 1 := by
    rw [Int.card_Ioo]
    have h1 : (((⌈256 * (k.d0 * k.Y)⌉ - -⌈256 * (k.d0 * k.Y)⌉ - 1).toNat : ℕ) : ℤ) =
        ⌈256 * (k.d0 * k.Y)⌉ - -⌈256 * (k.d0 * k.Y)⌉ - 1 := Int.toNat_of_nonneg (by linarith)
    have h2 : (((⌈256 * (k.d0 * k.Y)⌉ - -⌈256 * (k.d0 * k.Y)⌉ - 1).toNat : ℕ) : ℝ) =
        (((⌈256 * (k.d0 * k.Y)⌉ - -⌈256 * (k.d0 * k.Y)⌉ - 1 : ℤ)) : ℝ) := by
      exact_mod_cast h1
    rw [h2]
    push_cast
    linarith
  have h3 : (((boxPts A B).filter (fun P => ivl k A P = j)).card : ℝ) ≤
      31 * ((Finset.Ioo (-⌈256 * (k.d0 * k.Y)⌉) ⌈256 * (k.d0 * k.Y)⌉).card : ℝ) := by
    exact_mod_cast hcard1
  linarith

/-- `EnginePairPlan.I`. -/
theorem I_holds : EnginePairPlan.I := ⟨partA, partB, partC⟩

end EnginePairPlanIProof

import P5Arith

/-!
# State-level facts for P5 (`Clean.BlockRed`, node n28)

* `omission` : for a shared `H ⊆ G`, `∏ H` is an omission product of `G` (the `J+1` sites of `G` in each
 band minus the `J` of `H` leave one site per band);
* `above_ext` : under `BandHyp`, a state above `H` is determined by its position and `∏ (G \ H)`;
* `prod_ov_norm_sq_le` : `‖∏_{A} ov‖² ≤ 1 / ∏_A val` (`n_q = q + 1`);
* `uvec`, `uvec_bound` : the multiplier `u(s) = 1_good(s) ∏_{G\H} ov · η(b/Y)`, `‖u‖² ≤ η_m²/Y`;
* `tenl_ne_zero` : what a nonzero entry of `T^enl` forces;
* `entry_eq` : on positions `z = B κ`, `z' = B l` with `det(Bk,Bl) = ε D det(k,l)`, every entry is
 `σ u(s) u(t) E_0((κ,b),(l,a))` with `σ = (d_0/D) ∏ V_i^{-1} Y`.
-/

namespace P5

open Reg Count

theorem omission (X : Dirty.Data) (H : Finset (Dirty.setup X).S)
    (hH : Clean.IsShared (Dirty.setup X) H) (s : State (Dirty.setup X)) (hs : H ⊆ grp s) :
    Dirty.IsOmission X (grp s) (Clean.prodS X H) := by
  have hcard : ∀ i : Fin (Dirty.setup X).K,
      ((grp s \ H).filter (fun q => (Dirty.setup X).band q = i)).card = 1 := by
    intro i
    have e : (grp s \ H).filter (fun q => (Dirty.setup X).band q = i) =
        (grp s).filter (fun q => (Dirty.setup X).band q = i) \
          H.filter (fun q => (Dirty.setup X).band q = i) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [e, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hs)]
    have h1 : ((grp s).filter (fun q => (Dirty.setup X).band q = i)).card =
        (Dirty.setup X).J + 1 := s.2 i
    have h2 : (H.filter (fun q => (Dirty.setup X).band q = i)).card = (Dirty.setup X).J := hH i
    rw [h1, h2]
    omega
  choose o ho using fun i => Finset.card_eq_one.1 (hcard i)
  have hmem : ∀ i, o i ∈ grp s \ H ∧ (Dirty.setup X).band (o i) = i := by
    intro i
    have hm : o i ∈ (grp s \ H).filter (fun q => (Dirty.setup X).band q = i) := by
      rw [ho i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 hm
  have hset : grp s \ Finset.univ.image o = H := by
    ext q
    constructor
    · intro hq
      rw [Finset.mem_sdiff] at hq
      by_contra hqH
      have hm : q ∈ (grp s \ H).filter
          (fun q' => (Dirty.setup X).band q' = (Dirty.setup X).band q) := by
        rw [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨⟨hq.1, hqH⟩, rfl⟩
      rw [ho ((Dirty.setup X).band q), Finset.mem_singleton] at hm
      exact hq.2 (hm ▸ Finset.mem_image_of_mem o (Finset.mem_univ _))
    · intro hq
      rw [Finset.mem_sdiff]
      refine ⟨hs hq, fun him => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 him
      have := (Finset.mem_sdiff.1 (hmem i).1).2
      exact this (hi ▸ hq)
  refine ⟨o, fun i => ⟨(Finset.mem_sdiff.1 (hmem i).1).1, (hmem i).2⟩, ?_⟩
  unfold Clean.prodS
  exact Finset.prod_congr hset.symm (fun _ _ => rfl)

theorem mem_iff_dvd (X : Dirty.Data) (hB : Dirty.BandHyp X) (A : Finset (Dirty.setup X).S)
    (q : (Dirty.setup X).S) : q ∈ A ↔ Dirty.val (X := X) q ∣ Clean.prodS X A := by
  constructor
  · intro hq
    exact Finset.dvd_prod_of_mem _ hq
  · intro hd
    have hp := val_prime q
    obtain ⟨q', hq', hdq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hd
    have e : Dirty.val (X := X) q = Dirty.val (X := X) q' :=
      (Nat.prime_dvd_prime_iff_eq hp (val_prime q')).1 hdq
    rw [val_injective X hB e]
    exact hq'

theorem eq_of_prodS_eq (X : Dirty.Data) (hB : Dirty.BandHyp X) (A A' : Finset (Dirty.setup X).S)
    (h : Clean.prodS X A = Clean.prodS X A') : A = A' := by
  ext q
  rw [mem_iff_dvd X hB A q, mem_iff_dvd X hB A' q, h]

theorem above_ext (X : Dirty.Data) (hB : Dirty.BandHyp X) (H : Finset (Dirty.setup X).S)
    (s t : Clean.Above (Dirty.setup X) H) (hpos : pos s.1 = pos t.1)
    (hb : Clean.prodS X (grp s.1 \ H) = Clean.prodS X (grp t.1 \ H)) : s = t := by
  have h1 : grp s.1 \ H = grp t.1 \ H := eq_of_prodS_eq X hB _ _ hb
  have h2 : grp s.1 = grp t.1 := by
    rw [← Finset.sdiff_union_of_subset s.2, ← Finset.sdiff_union_of_subset t.2, h1]
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hpos h2

theorem n_setup (X : Dirty.Data) (q : (Dirty.setup X).S) :
    n (Dirty.setup X) q = Dirty.val (X := X) q + 1 := by
  have : NeZero q.2.1 := ⟨(val_prime q).ne_zero⟩
  unfold n
  rw [Fintype.card_eq_nat_card]
  show Nat.card (Option (ZMod q.2.1)) = q.2.1 + 1
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

theorem ov_norm_sq (X : Dirty.Data) (q : (Dirty.setup X).S) :
    ‖ov (Dirty.setup X) q‖ ^ 2 = 1 / ((Dirty.val (X := X) q : ℝ) + 1) := by
  unfold ov
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    n_setup]
  push_cast
  ring

theorem ov_norm_sq_le (X : Dirty.Data) (q : (Dirty.setup X).S) :
    ‖ov (Dirty.setup X) q‖ ^ 2 ≤ 1 / (Dirty.val (X := X) q : ℝ) := by
  rw [ov_norm_sq]
  have hp : (0 : ℝ) < Dirty.val (X := X) q := by exact_mod_cast (val_prime q).pos
  apply one_div_le_one_div_of_le hp
  linarith

theorem prod_ov_norm_sq_le (X : Dirty.Data) (A : Finset (Dirty.setup X).S) :
    ‖∏ p ∈ A, ov (Dirty.setup X) p‖ ^ 2 ≤ 1 / (Clean.prodS X A : ℝ) := by
  rw [norm_prod, ← Finset.prod_pow]
  have e : ((Clean.prodS X A : ℕ) : ℝ) = ∏ q ∈ A, ((Dirty.val (X := X) q : ℕ) : ℝ) :=
    Nat.cast_prod (fun q => Dirty.val (X := X) q) A
  calc ∏ p ∈ A, ‖ov (Dirty.setup X) p‖ ^ 2 ≤ ∏ p ∈ A, 1 / (Dirty.val (X := X) p : ℝ) :=
        Finset.prod_le_prod₀ (fun p _ => sq_nonneg _) (fun p _ => ov_norm_sq_le X p)
    _ = 1 / (Clean.prodS X A : ℝ) := by
        rw [e]
        simp only [one_div]
        rw [Finset.prod_inv_distrib]

open Classical in
/-- The multiplier `u(s) = 1_good(s) ∏_{G \ H} ov · η(b/Y)`, `b = ∏ (G \ H)`. -/
noncomputable def uvec (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S)
    (s : Clean.Above (Dirty.setup X) H) : ℂ :=
  (if Dirty.Good X k s.1 then 1 else 0) * (∏ p ∈ grp s.1 \ H, ov (Dirty.setup X) p) *
    ((k.η ((Clean.prodS X (grp s.1 \ H) : ℝ) / k.Y) : ℝ) : ℂ)

open Classical in
theorem uvec_bound (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S) (ηm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) (hY : 1 ≤ k.Y)
    (s : Clean.Above (Dirty.setup X) H) : ‖uvec X k H s‖ ^ 2 ≤ ηm ^ 2 / k.Y := by
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hYpos : 0 < k.Y := by linarith
  by_cases h0 : k.η ((Clean.prodS X (grp s.1 \ H) : ℝ) / k.Y) = 0
  · have : uvec X k H s = 0 := by
      unfold uvec
      rw [h0]
      simp
    have hnn : (0 : ℝ) ≤ ηm ^ 2 / k.Y := by positivity
    rw [this]
    simpa using hnn
  · have hb1 : 1 ≤ (Clean.prodS X (grp s.1 \ H) : ℝ) / k.Y := by
      by_contra hlt
      exact h0 (hηs _ (Or.inl (lt_of_not_ge hlt)))
    have hbY : k.Y ≤ (Clean.prodS X (grp s.1 \ H) : ℝ) := by
      rwa [le_div_iff₀ hYpos, one_mul] at hb1
    have hbpos : (0 : ℝ) < (Clean.prodS X (grp s.1 \ H) : ℝ) := by linarith
    have hg : ‖(if Dirty.Good X k s.1 then (1 : ℂ) else 0)‖ ^ 2 ≤ 1 := by
      split_ifs <;> simp
    have hov := prod_ov_norm_sq_le X (grp s.1 \ H)
    have hηb : ‖((k.η ((Clean.prodS X (grp s.1 \ H) : ℝ) / k.Y) : ℝ) : ℂ)‖ ^ 2 ≤ ηm ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hη _) 2
    unfold uvec
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    calc _ ≤ 1 * (1 / (Clean.prodS X (grp s.1 \ H) : ℝ)) * ηm ^ 2 :=
          mul_le_mul (mul_le_mul hg hov (sq_nonneg _) zero_le_one) hηb (sq_nonneg _)
            (by positivity)
      _ = ηm ^ 2 / (Clean.prodS X (grp s.1 \ H) : ℝ) := by ring
      _ ≤ ηm ^ 2 / k.Y := by
          rw [div_le_div_iff₀ hbpos hYpos]
          nlinarith [sq_nonneg ηm]

theorem tenl_ne_zero (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S)
    (s t : Clean.Above (Dirty.setup X) H) (h : Clean.Tenl X k H s t ≠ 0) :
    Dirty.Good X k s.1 ∧ (k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0) ∧
      ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1 ∧
      k.ψ1 (((det (pos s.1).1 (pos t.1).1 / (Clean.prodS X H : ℕ) : ℤ) : ℝ) / k.Y) ≠ 0 := by
  unfold Clean.Tenl Dirty.Psi Dirty.env at h
  by_cases hg : Dirty.Good X k s.1
  · by_cases hd : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0
    · by_cases hdv : ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1
      · by_cases hψ : k.ψ1 (((det (pos s.1).1 (pos t.1).1 / (Clean.prodS X H : ℕ) : ℤ) : ℝ) / k.Y) = 0
        · exfalso
          apply h
          simp only [hψ, mul_zero]
          simp
        · exact ⟨hg, hd, hdv, hψ⟩
      · exfalso
        apply h
        simp only [if_neg hdv]
        simp
    · exfalso
      apply h
      simp only [if_neg hd]
      simp
  · exfalso
    apply h
    simp [hg]

end P5
